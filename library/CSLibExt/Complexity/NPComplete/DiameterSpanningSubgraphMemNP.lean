/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DiameterSpanningSubgraphDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# DIAMETER SPANNING SUBGRAPH belongs to NP

The certificate annotates the edges with suffix sums of the chosen weights and gives an
all-pairs table. A non-diagonal entry points to a shorter walk in number of hops, not
necessarily in weighted length: lengths may vanish. For completeness take shortest walks,
breaking ties by the number of hops. The verifier only scans supplied lists, never a range
specified by a binary input. Its polynomial-time proof composes tests on decoded values,
using the raw frame loops even for noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)
open MaximumLeafSpanningTree (length_encode_list_le)

/-! ### Composing polynomial-time tests on decoded records -/

private abbrev Bits := List Bool

-- On inputs that decode, a reader produces some encoding of the desired field. Requiring
-- canonical output here would rule out projecting fields of a noncanonical input.
private def Reads {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ {s a}, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests {α : Type} [BitstringEncoding α] (P : α → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ {s a}, bitDecode s = some a → (t s = true ↔ P a)

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  {f : α → β × γ} {P Q : α → Prop} {a b c : α → ℕ}

private theorem readId : Reads (fun x : α => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

private theorem Reads.left (hf : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨g, hg, H⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun h => (decode_pair_fields (H h)).1⟩

private theorem Reads.right (hf : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨g, hg, H⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun h => (decode_pair_fields (H h)).2⟩

private theorem readConst (v : ℕ) : Reads fun _ : α => v :=
  ⟨_, polyConst (bitEncode v), fun _ => bitDecode_bitEncode _⟩

private theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∧ Q x := by
  obtain ⟨p, hp, H⟩ := hp
  obtain ⟨q, hq, K⟩ := hq
  refine ⟨_, combine Bool.and hp hq, fun h => ?_⟩
  simp only [Bool.and_eq_true, H h, K h]

private theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∨ Q x := by
  obtain ⟨p, hp, H⟩ := hp
  obtain ⟨q, hq, K⟩ := hq
  refine ⟨_, combine Bool.or hp hq, fun h => ?_⟩
  simp only [Bool.or_eq_true, H h, K h]

private theorem Tests.not (hp : Tests P) : Tests fun x => ¬ P x := by
  obtain ⟨p, hp, H⟩ := hp
  refine ⟨_, polyNotB hp, fun h => ?_⟩
  simp [← H h]

private theorem Reads.eq (ha : Reads a) (hb : Reads b) : Tests fun x => a x = b x := by
  obtain ⟨u, hu, H⟩ := ha
  obtain ⟨v, hv, K⟩ := hb
  refine ⟨_, polyNatEq hu hv, fun h => ?_⟩
  rw [decide_eq_true_iff, Option.some.inj (H h), Option.some.inj (K h)]

private theorem Reads.lt (ha : Reads a) (hb : Reads b) : Tests fun x => a x < b x := by
  obtain ⟨u, hu, H⟩ := ha
  obtain ⟨v, hv, K⟩ := hb
  refine ⟨_, polyNatLt hu hv, fun h => ?_⟩
  rw [decide_eq_true_iff, Option.some.inj (H h), Option.some.inj (K h)]

private theorem Reads.add (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests fun x => a x + b x = c x := by
  obtain ⟨u, hu, H⟩ := ha
  obtain ⟨v, hv, K⟩ := hb
  obtain ⟨w, hw, L⟩ := hc
  refine ⟨_, polyNatAdd hu hv hw, fun h => ?_⟩
  rw [decide_eq_true_iff, Option.some.inj (H h), Option.some.inj (K h), Option.some.inj (L h)]

private theorem pack_decode {x y : Bits} {u : α} {v : β}
    (hx : bitDecode x = some u) (hy : bitDecode y = some v) :
    bitDecode (delimit x ++ y) = some (u, v) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hx, hy]

private theorem Tests.all {l : α → List β} {p : α → β → Prop} (hl : Reads l)
    (hp : Tests fun x : α × β => p x.1 x.2) : Tests fun x => ∀ y ∈ l x, p x y := by
  classical
  obtain ⟨g, hg, G⟩ := hl
  obtain ⟨t, ht, T⟩ := hp
  obtain ⟨i, hi, I⟩ := readId (α := α)
  refine ⟨_, polyAllF (P := fun s b => t (delimit s ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hi hg, ?_⟩
  intro s x h
  rw [allF_decode (Q := fun y => decide (p x y)) (G h)]
  · simp
  · intro b y hy
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact T (pack_decode (I h) hy)

private theorem Tests.ex {l : α → List β} {p : α → β → Prop} (hl : Reads l)
    (hp : Tests fun x : α × β => p x.1 x.2) : Tests fun x => ∃ y ∈ l x, p x y := by
  simpa only [not_forall, exists_prop, not_not] using
    (Tests.all (p := fun x y => ¬ p x y) hl hp.not).not

private theorem Tests.zip {l : α → List β} {r : α → List γ} {p : β → γ → Prop}
    (hl : Reads l) (hr : Reads r) (hp : Tests fun x : β × γ => p x.1 x.2) :
    Tests fun x => List.Forall₂ p (l x) (r x) := by
  classical
  obtain ⟨u, hu, U⟩ := hl
  obtain ⟨v, hv, V⟩ := hr
  obtain ⟨t, ht, T⟩ := hp
  refine ⟨_, polyAll2 (P := fun _ a b => t (delimit a ++ b))
    ((polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp ht)
    (polyConst []) hu hv, ?_⟩
  intro s x h
  rw [all2_decode (Q := fun a b => decide (p a b)) (U h) (V h)]
  · simp [List.forall₂_iff_zip, List.all_eq_true, Prod.forall]
  · intro a b y z hy hz
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact T (pack_decode hy hz)

private theorem Reads.next {l : α → List β} (hl : Reads l) (z : β) :
    Reads fun x => (l x ++ [z]).tail := by
  obtain ⟨u, hu, U⟩ := hl
  refine ⟨_, (polyAppend hu (polyConst (delimit (bitEncode z)))).comp polyAfterFrame, ?_⟩
  intro s x h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (U h)
  have H : List.Forall₂ (fun b y => bitDecode b = some y) (bs ++ [bitEncode z]) (l x ++ [z]) :=
    List.rel_append (List.mapM_eq_some_iff_forall₂.mp hm)
      (List.Forall₂.cons (bitDecode_bitEncode z) List.Forall₂.nil)
  have e : u s ++ delimit (bitEncode z) = ((bs ++ [bitEncode z]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks (afterFrame (u s ++ _))).bind (List.mapM bitDecode) =
    some (l x ++ [z]).tail
  rw [e]
  generalize bs ++ [bitEncode z] = ps, l x ++ [z] = ys at H ⊢
  cases H with
  | nil => rfl
  | cons _ htail =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit,
      undelimitBlocks_flatten_delimit, Option.bind_some, List.tail_cons]
    exact List.mapM_eq_some_iff_forall₂.mpr htail

private theorem Tests.chain {l : α → List β} {p : β → β → Prop} (hl : Reads l) (z : β)
    (hp : Tests fun x : β × β => p x.1 x.2) : Tests fun x => (l x ++ [z]).IsChain p := by
  simpa only [List.isChain_iff_forall₂, List.dropLast_concat] using
    Tests.zip (p := p) hl (hl.next z) hp

end

/-! ### The certificate -/

private abbrev Inst := DiameterSpanningSubgraphInstance
private abbrev Edge := ℕ × ℕ × ℕ × ℕ

-- An edge, decreasing position, suffix cost including this edge, suffix cost after it.
private abbrev Row := Edge × ℕ × ℕ × ℕ

-- Source, destination, number of hops and weighted length.
private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List Row × List ℕ × List Entry

private def stopRow : Row := ((0, 0, 0, 0), 0, 0, 0)

private def Link (r s : Row) : Prop := s.2.1 < r.2.1 ∧ r.2.2.2 = s.2.2.1

private def ends (e : Edge) := (e.1, e.2.1)

private def Joins (e : Edge) (u v : ℕ) : Prop := ends e = (u, v) ∨ ends e = (v, u)

-- A strict cost drop selects an edge. The final sentinel forces the suffix cost to end at
-- zero. Decreasing positions let us detect repeated endpoints without counting occurrences.
private def Rows (i : Inst) (rs : List Row) : Prop :=
  rs.map Prod.fst = i.2.1 ∧ (rs ++ [stopRow]).IsChain Link ∧
  (∀ r ∈ rs, ¬ i.2.2.1 < r.2.2.1 ∧
    (r.2.2.1 = r.2.2.2 ∨ r.1.2.2.1 + r.2.2.2 = r.2.2.1)) ∧
  ∀ r ∈ rs, ∀ s ∈ rs, ¬ ends r.1 = ends s.1 ∨ r.2.1 = s.2.1

private def VertexList (n : ℕ) (vs : List ℕ) : Prop :=
  (n = 0 ∨ ∃ v ∈ vs, v = 0) ∧
    ∀ v ∈ vs, v + 1 = n ∨ ∃ w ∈ vs, v + 1 = w

-- One local justification per entry suffices. Soundness needs only an upper bound on the
-- realised length, so even a diagonal entry need not carry the exact length zero.
private def Routes (rs : List Row) (vs : List ℕ) (ps : List Entry) (K : ℕ) : Prop :=
  (∀ u ∈ vs, ∀ v ∈ vs, ∃ p ∈ ps, p.1 = u ∧ p.2.1 = v ∧ ¬ K < p.2.2.2) ∧
  ∀ p ∈ ps, p.1 = p.2.1 ∨ ∃ q ∈ ps, q.2.1 = p.2.1 ∧ q.2.2.1 < p.2.2.1 ∧
    ∃ r ∈ rs, r.2.2.2 < r.2.2.1 ∧ Joins r.1 p.1 q.1 ∧ r.1.2.2.2 + q.2.2.2 = p.2.2.2

private def Check (i : Inst) (c : Cert) : Prop :=
  0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ ¬ e.1 = e.2.1 ∧ 0 < e.2.2.1 ∧
    ∀ f ∈ i.2.1, ¬ ends f = (e.2.1, e.1)) ∧
  Rows i c.1 ∧ VertexList i.1 c.2.1 ∧ Routes c.1 c.2.1 c.2.2 i.2.2.2

/-! ### Polynomial time -/

private theorem testRows : Tests fun x : Inst × Cert => Rows x.1 x.2.1 := by
  have x := readId (α := Inst × Cert)
  have r := readId (α := Row × Edge)
  have s := readId (α := Row × Row)
  have a := readId (α := (Inst × Cert) × Row)
  have b := readId (α := ((Inst × Cert) × Row) × Row)
  unfold Rows
  simp only [← List.forall₂_eq_eq_eq (α := Edge), List.forall₂_map_left_iff, Prod.ext_iff, ends]
  refine Tests.and (Tests.zip x.right.left x.left.right.left ?_) ?_
  · exact (r.left.left.left.eq r.right.left).and ((r.left.left.right.left.eq r.right.right.left).and
      ((r.left.left.right.right.left.eq r.right.right.right.left).and
        (r.left.left.right.right.right.eq r.right.right.right.right)))
  refine Tests.and (Tests.chain x.right.left stopRow ?_) ?_
  · exact (s.right.right.left.lt s.left.right.left).and
      (s.left.right.right.right.eq s.right.right.right.left)
  refine Tests.and (Tests.all x.right.left ?_)
    (Tests.all x.right.left (Tests.all a.left.right.left ?_))
  · have t := a.right.right.right
    exact (a.left.left.right.right.left.lt t.left).not.and
      ((t.left.eq t.right).or (a.right.left.right.right.left.add t.right t.left))
  · have u := b.left.right
    have v := b.right
    exact ((u.left.left.eq v.left.left).and (u.left.right.left.eq v.left.right.left)).not.or
      (u.right.left.eq v.right.left)

private theorem testVertices : Tests fun x : Inst × Cert => VertexList x.1.1 x.2.2.1 := by
  have x := readId (α := Inst × Cert)
  have v := readId (α := (Inst × Cert) × ℕ)
  have w := readId (α := ((Inst × Cert) × ℕ) × ℕ)
  unfold VertexList
  refine Tests.and (Tests.or (x.left.left.eq (readConst 0)) (Tests.ex x.right.right.left ?_))
    (Tests.all x.right.right.left (Tests.or ?_ (Tests.ex v.left.right.right.left ?_)))
  · exact v.right.eq (readConst 0)
  · exact v.right.add (readConst 1) v.left.left.left
  · exact w.left.right.add (readConst 1) w.right

private theorem testRoutes : Tests fun x : Inst × Cert =>
    Routes x.2.1 x.2.2.1 x.2.2.2 x.1.2.2.2 := by
  have x := readId (α := Inst × Cert)
  have u := readId (α := (Inst × Cert) × ℕ)
  have v := readId (α := ((Inst × Cert) × ℕ) × ℕ)
  have a := readId (α := (((Inst × Cert) × ℕ) × ℕ) × Entry)
  have p := readId (α := (Inst × Cert) × Entry)
  have q := readId (α := ((Inst × Cert) × Entry) × Entry)
  have b := readId (α := (((Inst × Cert) × Entry) × Entry) × Row)
  unfold Routes
  refine Tests.and (Tests.all x.right.right.left (Tests.all u.left.right.right.left
    (Tests.ex v.left.left.right.right.right ?_))) (Tests.all x.right.right.right ?_)
  · exact (a.right.left.eq a.left.left.right).and ((a.right.right.left.eq a.left.right).and
      (a.left.left.left.left.right.right.right.lt a.right.right.right.right).not)
  refine Tests.or (p.right.left.eq p.right.right.left) (Tests.ex p.left.right.right.right ?_)
  refine Tests.and (q.right.right.left.eq q.left.right.right.left)
    (Tests.and (q.right.right.right.left.lt q.left.right.right.right.left)
      (Tests.ex q.left.left.right.left ?_))
  have e := b.right.left
  have y := b.left.left.right
  have z := b.left.right
  simp only [Joins, ends, Prod.mk.injEq]
  exact (b.right.right.right.right.lt b.right.right.right.left).and
    ((((e.left.eq y.left).and (e.right.left.eq z.left)).or
      ((e.left.eq z.left).and (e.right.left.eq y.left))).and
      (e.right.right.right.add z.right.right.right y.right.right.right))

private theorem testCheck : Tests fun x : Inst × Cert => Check x.1 x.2 := by
  have x := readId (α := Inst × Cert)
  have y := readId (α := (Inst × Cert) × Edge)
  have z := readId (α := ((Inst × Cert) × Edge) × Edge)
  unfold Check
  refine Tests.and ((readConst 0).lt x.left.right.right.left)
    (Tests.and ((readConst 0).lt x.left.right.right.right)
      (Tests.and (Tests.all x.left.right.left ?_) (testRows.and (testVertices.and testRoutes))))
  have e := y.right
  have n := y.left.left.left
  refine Tests.and (e.left.lt n) (Tests.and (e.right.left.lt n)
    (Tests.and (e.left.eq e.right.left).not (Tests.and ((readConst 0).lt e.right.right.left)
      (Tests.all y.left.left.right.left ?_))))
  simp only [ends, Prod.mk.injEq]
  exact ((z.right.left.eq z.left.right.right.left).and
    (z.right.right.left.eq z.left.right.left)).not

/-! ### Decoding an accepting certificate -/

private def cost (es : List Edge) := (es.map fun e => e.2.2.1).sum

private def kept (rs : List Row) :=
  (rs.filter fun r => decide (r.2.2.2 < r.2.2.1)).map Prod.fst

private theorem kept_mem {rs : List Row} {e : Edge} :
    e ∈ kept rs ↔ ∃ r ∈ rs, r.2.2.2 < r.2.2.1 ∧ r.1 = e := by
  simp [kept, and_assoc]

private theorem kept_sublist {i : Inst} {rs : List Row} (h : Rows i rs) :
    (kept rs).Sublist i.2.1 := by
  rw [← h.1]
  exact List.filter_sublist.map _

private theorem chain_cons {r : Row} {rs : List Row} :
    (r :: rs ++ [stopRow]).IsChain Link ↔
      Link r (rs.headD stopRow) ∧ (rs ++ [stopRow]).IsChain Link := by
  cases rs <;> simp [List.isChain_cons_cons]

private theorem kept_cost {rs : List Row} (hc : (rs ++ [stopRow]).IsChain Link)
    (hs : ∀ r ∈ rs, r.2.2.1 = r.2.2.2 ∨ r.1.2.2.1 + r.2.2.2 = r.2.2.1) :
    cost (kept rs) = (rs.headD stopRow).2.2.1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨⟨-, he⟩, ht⟩ := chain_cons.mp hc
    have h := ih ht fun s h => hs s (List.mem_cons_of_mem _ h)
    have hr := hs r List.mem_cons_self
    by_cases hk : r.2.2.2 < r.2.2.1
    · have e : kept (r :: rs) = r.1 :: kept rs := by simp [kept, hk]
      rw [e, List.headD_cons]
      change r.1.2.2.1 + cost (kept rs) = _
      omega
    · have e : kept (r :: rs) = kept rs := by simp [kept, hk]
      rw [e, List.headD_cons]
      omega

private theorem checked_wf {i : Inst} {c : Cert} (h : Check i c) : WellFormed i := by
  obtain ⟨hb, hk, he, ⟨hm, hc, -, hd⟩, -⟩ := h
  refine ⟨⟨?_, ?_⟩, fun e h => (he e h).2.2.2.1, hb, hk⟩
  · have hp : ((c.1 ++ [stopRow]).map fun r => r.2.1).IsChain (· > ·) :=
      (List.isChain_map _).mpr (hc.imp fun _ _ h => h.1)
    rw [List.isChain_iff_pairwise, List.map_append, List.pairwise_append] at hp
    unfold endpoints
    rw [← hm, List.map_map]
    apply List.Nodup.map_on _ (hp.1.nodup.of_map _)
    intro r hr s hs eq
    exact List.inj_on_of_nodup_map hp.1.nodup hr hs ((hd r hr s hs).resolve_left (not_not.mpr eq))
  · rw [endpoints, List.forall_mem_map]
    intro e h
    obtain ⟨hu, hv, hn, -, hr⟩ := he e h
    exact ⟨hu, hv, hn, fun H => by obtain ⟨f, hf, eq⟩ := List.mem_map.mp H; exact hr f hf eq⟩

private theorem edge_length {i : Inst} (hw : WellFormed i) {e : Edge} (he : e ∈ i.2.1)
    {u v : Fin i.1} (hj : Joins e u v) : edgeLength i s(u, v) = e.2.2.2 := by
  let test : Edge → Bool := fun f => decide (s(u.val, v.val) = s(f.1, f.2.1))
  have good : test e = true := by
    simp only [test, decide_eq_true_iff, Sym2.eq_iff]
    simp only [Joins, ends, Prod.mk.injEq] at hj
    grind
  have hs : (i.2.1.find? test).isSome := List.find?_isSome.mpr ⟨e, he, good⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  have hmem := List.mem_of_find?_eq_some hf
  have good' : test f = true := List.find?_some hf
  have eq := (of_decide_eq_true good).symm.trans (of_decide_eq_true good')
  have hfe : e = f := by
    rcases Sym2.eq_iff.mp eq with h | h
    · exact List.inj_on_of_nodup_map hw.1.1 he hmem (Prod.ext h.1 h.2)
    · have hm : ends e ∈ endpoints i.2.1 := List.mem_map_of_mem he
      exact ((hw.1.2 _ hm).2.2.2 (List.mem_map.mpr ⟨f, hmem, Prod.ext h.2.symm h.1.symm⟩)).elim
  change ((i.2.1.find? test).map _).getD 0 = _
  rw [hf, hfe]
  rfl

private theorem adj_iff {i : Inst} {es : List Edge} {u v : Fin i.1} :
    (spanning i es).Adj u v ↔ u ≠ v ∧ ∃ e ∈ es, Joins e u v := by
  simp only [spanning, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, endpoints,
    List.mem_map, Joins, ends]
  grind

private theorem walk_cons {i : Inst} {G : SimpleGraph (Fin i.1)} {u v w : Fin i.1}
    (a : G.Adj u v) (p : G.Walk v w) :
    walkLength i (.cons a p) = edgeLength i s(u, v) + walkLength i p := by
  simp [walkLength]

private theorem route_sound {i : Inst} (hw : WellFormed i) {rs : List Row} (hr : Rows i rs)
    {vs : List ℕ} {ps : List Entry} (hp : Routes rs vs ps i.2.2.2)
    (p : Entry) (hm : p ∈ ps) (u v : Fin i.1) (hu : p.1 = u) (hv : p.2.1 = v) :
    ∃ w : (spanning i (kept rs)).Walk u v, walkLength i w ≤ p.2.2.2 := by
  rcases hp.2 p hm with he | ⟨q, hq, ht, hd, r, hmem, hlt, hj, hlen⟩
  · have : u = v := Fin.ext (hu.symm.trans (he.trans hv))
    subst v
    exact ⟨.nil, Nat.zero_le _⟩
  have hk : r.1 ∈ kept rs := kept_mem.mpr ⟨r, hmem, hlt, rfl⟩
  have hi := (kept_sublist hr).subset hk
  have he : ends r.1 ∈ endpoints i.2.1 := List.mem_map_of_mem hi
  obtain ⟨ha, hb, hn, -⟩ := hw.1.2 _ he
  simp only [ends] at ha hb hn
  rw [hu] at hj
  have H : q.1 < i.1 ∧ u.val ≠ q.1 := by
    simp only [Joins, ends, Prod.mk.injEq] at hj
    grind
  let z : Fin i.1 := ⟨q.1, H.1⟩
  have a : (spanning i (kept rs)).Adj u z :=
    adj_iff.mpr ⟨fun e => H.2 (congrArg Fin.val e), r.1, hk, hj⟩
  obtain ⟨w, hw'⟩ := route_sound hw hr hp q hq z v rfl (ht.trans hv)
  refine ⟨.cons a w, ?_⟩
  rw [walk_cons, edge_length hw hi (u := u) (v := z) hj, ← hlen]
  exact Nat.add_le_add_left hw' _
termination_by p.2.2.1

private theorem vertices_cover {n : ℕ} {vs : List ℕ} (h : VertexList n vs) (v : ℕ)
    (hv : v < n) : v ∈ vs := by
  induction v with
  | zero => obtain ⟨w, hw, rfl⟩ := h.1.resolve_left (by omega); exact hw
  | succ v ih =>
    obtain ⟨w, hw, he⟩ := (h.2 v (ih (by omega))).resolve_left (by omega)
    exact he.symm ▸ hw

private theorem check_sound {i : Inst} {c : Cert} (h : Check i c) :
    WellFormed i ∧ DiameterSpanningSubgraphFeasible i := by
  have hw := checked_wf h
  obtain ⟨-, -, -, hr, hv, hp⟩ := h
  refine ⟨hw, kept c.1, kept_sublist hr, ?_, fun u v => ?_⟩
  · change cost (kept c.1) ≤ _
    rw [kept_cost hr.2.1 (fun r h => (hr.2.2.1 r h).2)]
    have h := hr.2.2.1
    cases e : c.1 with
    | nil => exact Nat.zero_le _
    | cons r rs => exact not_lt.mp (h r (by simp [e])).1
  · obtain ⟨p, hm, hu, ht, hk⟩ := hp.1 u (vertices_cover hv _ u.isLt) v (vertices_cover hv _ v.isLt)
    obtain ⟨w, hw'⟩ := route_sound hw hr hp p hm u v hu ht
    exact ⟨w, hw'.trans (not_lt.mp hk)⟩

/-! ### Annotating the selected sublist -/

private def Marked (es fs : List Edge) (rs : List Row) : Prop :=
  rs.map Prod.fst = es ∧ kept rs = fs ∧ (rs ++ [stopRow]).IsChain Link ∧
  (rs.headD stopRow).2.1 = es.length ∧ (rs.headD stopRow).2.2.1 = cost fs ∧
  ∀ r ∈ rs, r.2.1 ≤ es.length ∧ r.2.2.1 ≤ cost fs ∧ r.2.2.2 ≤ cost fs ∧
    (r.2.2.1 = r.2.2.2 ∨ r.1.2.2.1 + r.2.2.2 = r.2.2.1)

private theorem mark_cons {es fs : List Edge} {rs : List Row} (h : Marked es fs rs)
    (e : Edge) (gs : List Edge) (hg : gs = fs ∨ gs = e :: fs ∧ 0 < e.2.2.1) :
    ∃ rs, Marked (e :: es) gs rs := by
  obtain ⟨hm, hk, hc, hn, hw, ha⟩ := h
  have hcost : cost fs ≤ cost gs := by
    rcases hg with rfl | ⟨rfl, -⟩ <;> simp [cost]
  let r : Row := (e, es.length + 1, cost gs, cost fs)
  refine ⟨r :: rs, by simp [r, hm], ?_, chain_cons.mpr ⟨?_, hc⟩, rfl, rfl, ?_⟩
  · rcases hg with rfl | ⟨rfl, hp⟩
    · simpa [kept, r] using hk
    · have hlt : cost fs < cost (e :: fs) := by simp [cost, hp]
      simpa [kept, r, hlt] using hk
  · exact ⟨by change _ < es.length + 1; omega, hw.symm⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | ht
    · refine ⟨le_rfl, le_rfl, hcost, ?_⟩
      rcases hg with rfl | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨hi, ht, hw, he⟩ := ha s ht
      exact ⟨hi.trans (Nat.le_succ _), ht.trans hcost, hw.trans hcost, he⟩

private theorem mark {es fs : List Edge} (h : fs.Sublist es) (hw : ∀ e ∈ es, 0 < e.2.2.1) :
    ∃ rs, Marked es fs rs := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl, by simp, rfl, rfl, by simp⟩
  | cons e h ih =>
    obtain ⟨rs, hr⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact mark_cons hr e _ (Or.inl rfl)
  | cons_cons e h ih =>
    obtain ⟨rs, hr⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact mark_cons hr e _ (Or.inr ⟨rfl, hw e List.mem_cons_self⟩)

private theorem rows_of_marked {i : Inst} (hw : WellFormed i) {fs : List Edge} {rs : List Row}
    (hm : Marked i.2.1 fs rs) (hb : cost fs ≤ i.2.2.1) : Rows i rs := by
  obtain ⟨he, -, hc, -, -, ha⟩ := hm
  refine ⟨he, hc, fun r hr => ?_, fun r hr s hs => ?_⟩
  · obtain ⟨-, h, -, h'⟩ := ha r hr
    exact ⟨not_lt.mpr (h.trans hb), h'⟩
  · have hd := hw.1.1
    rw [endpoints, ← he, List.map_map] at hd
    exact or_iff_not_imp_left.mpr fun hn =>
      congrArg (fun t : Row => t.2.1) (List.inj_on_of_nodup_map hd hr hs (not_not.mp hn))

/-! ### Shortest walks, breaking ties by hop count -/

private def Optimal {i : Inst} {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    (w : G.Walk u v) : Prop :=
  ∀ p : G.Walk u v, walkLength i w ≤ walkLength i p ∧
    (walkLength i p ≤ walkLength i w → w.length ≤ p.length)

private theorem optimal_exists (i : Inst) {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    (w : G.Walk u v) : ∃ p : G.Walk u v, Optimal (i := i) p := by
  classical
  have h : ∃ d : ℕ, ∃ p : G.Walk u v, walkLength i p = d := ⟨_, w, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec h
  have k : ∃ n, ∃ p : G.Walk u v, walkLength i p = Nat.find h ∧ p.length = n :=
    ⟨_, s, hs, rfl⟩
  obtain ⟨p, hp, hl⟩ := Nat.find_spec k
  refine ⟨p, fun q => ?_⟩
  have hq : Nat.find h ≤ walkLength i q := Nat.find_min' h ⟨q, rfl⟩
  rw [hp, hl]
  exact ⟨hq, fun he => Nat.find_min' k ⟨q, le_antisymm he hq, rfl⟩⟩

private theorem optimal_short {i : Inst} {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    {w : G.Walk u v} (h : Optimal (i := i) w) : w.length < i.1 := by
  have hle : walkLength i w.bypass ≤ walkLength i w :=
    (w.edges_bypass_sublist_edges.map (edgeLength i)).sum_le_sum fun _ _ => Nat.zero_le _
  exact lt_of_le_of_lt ((h _).2 hle) (by simpa using w.bypass_isPath.length_lt)

private def entry (i : Inst) {G : SimpleGraph (Fin i.1)} {u v : Fin i.1}
    (w : G.Walk u v) : Entry := (u, v, w.length, walkLength i w)

private theorem optimal_step {i : Inst} (hw : WellFormed i) {rs : List Row} (hr : Rows i rs)
    (W : ∀ u v, (spanning i (kept rs)).Walk u v) (ho : ∀ u v, Optimal (i := i) (W u v))
    {u v : Fin i.1} (w : (spanning i (kept rs)).Walk u v) (hw' : Optimal (i := i) w)
    (hne : u.val ≠ v.val) : ∃ z : Fin i.1, (W z v).length < w.length ∧
      ∃ r ∈ rs, r.2.2.2 < r.2.2.1 ∧ Joins r.1 u z ∧
        r.1.2.2.2 + walkLength i (W z v) = walkLength i w := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons a z v h p =>
    obtain ⟨-, e, he, hj⟩ := adj_iff.mp h
    obtain ⟨r, hm, hlt, rfl⟩ := kept_mem.mp he
    have eq := edge_length hw ((kept_sublist hr).subset he) (u := u) (v := z) hj
    have hl : walkLength i (.cons h (W z v)) ≤ walkLength i (.cons h p) := by
      rw [walk_cons, walk_cons]
      exact Nat.add_le_add_left ((ho z v p).1) _
    have ht := le_antisymm hl (hw' (.cons h (W z v))).1
    have hd : (W z v).length ≤ p.length := by
      apply (ho z v p).2
      rw [walk_cons, walk_cons] at ht
      exact (Nat.add_left_cancel ht).symm.le
    rw [walk_cons h (W z v), eq] at ht
    exact ⟨z, Nat.lt_succ_of_le hd, r, hm, hlt, hj, ht⟩

private theorem routes_exist {i : Inst} (hw : WellFormed i) {rs : List Row} (hr : Rows i rs)
    (h : ∀ u v, ∃ p : (spanning i (kept rs)).Walk u v, walkLength i p ≤ i.2.2.2) :
    ∃ ps : List Entry, Routes rs (List.range i.1) ps i.2.2.2 ∧ ps.length = i.1 * i.1 ∧
      ∀ p ∈ ps, p.1 < i.1 ∧ p.2.1 < i.1 ∧ p.2.2.1 < i.1 ∧ p.2.2.2 ≤ i.2.2.2 := by
  classical
  choose W ho using fun u v => optimal_exists i (h u v).choose
  have hk (u v : Fin i.1) : walkLength i (W u v) ≤ i.2.2.2 :=
    (ho u v _).1.trans (h u v).choose_spec
  let vs := List.finRange i.1
  let ps := (vs ×ˢ vs).map fun uv => entry i (W uv.1 uv.2)
  have mem (u v : Fin i.1) : entry i (W u v) ∈ ps :=
    List.mem_map.mpr ⟨(u, v), List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩
  refine ⟨ps, ⟨?_, ?_⟩, by simp [ps, vs, List.length_product], ?_⟩
  · intro u hu v hv
    let a : Fin i.1 := ⟨u, List.mem_range.mp hu⟩
    let b : Fin i.1 := ⟨v, List.mem_range.mp hv⟩
    exact ⟨_, mem a b, rfl, rfl, not_lt.mpr (hk a b)⟩
  · intro p hp
    obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hp
    by_cases he : u.val = v.val
    · exact Or.inl he
    obtain ⟨z, hz, H⟩ := optimal_step hw hr W ho (W u v) (ho u v) he
    exact Or.inr ⟨_, mem z v, rfl, hz, H⟩
  · intro p hp
    obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨u.isLt, v.isLt, optimal_short (ho u v), hk u v⟩

/-! ### Size of the certificate -/

-- A vertex other than zero occurs as an endpoint of the first edge on its way to zero.
private theorem vertex_bound {i : Inst} (h : DiameterSpanningSubgraphFeasible i) :
    i.1 ≤ 2 * i.2.1.length + 1 := by
  by_cases hn : i.1 = 0
  · omega
  obtain ⟨fs, hf, -, hw⟩ := h
  let z : Fin i.1 := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hsub : List.range i.1 ⊆ 0 :: (i.2.1.map Prod.fst ++ i.2.1.map fun e => e.2.1) := by
    intro a ha
    let u : Fin i.1 := ⟨a, List.mem_range.mp ha⟩
    obtain ⟨w, -⟩ := hw u z
    have step : ∀ {v t}, (spanning i fs).Walk v t → v = t ∨ ∃ b, (spanning i fs).Adj v b := by
      intro v t p
      cases p with
      | nil => exact Or.inl rfl
      | cons h _ => exact Or.inr ⟨_, h⟩
    rcases step w with h | ⟨b, hb⟩
    · exact List.mem_cons.mpr (Or.inl (congrArg Fin.val h))
    obtain ⟨-, e, he, hj⟩ := adj_iff.mp hb
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr
    rcases hj with h | h
    · exact Or.inl (List.mem_map.mpr ⟨e, hf.subset he, congrArg Prod.fst h⟩)
    · exact Or.inr (List.mem_map.mpr ⟨e, hf.subset he, congrArg Prod.snd h⟩)
  simpa [two_mul] using List.nodup_range.length_le_of_subset hsub

private theorem edge_bits (e : Edge) :
    (bitEncode e).length = 2 * e.1.size + 2 * e.2.1.size + 2 * e.2.2.1.size + e.2.2.2.size + 3 := by
  change (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
    (delimit (bitEncode e.2.2.1) ++ bitEncode e.2.2.2))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem size_of_nat {b : Bits} {n : ℕ} (h : bitDecode b = some n) : n.size ≤ b.length + 1 :=
  (Option.some.inj h : decodeNat b = n) ▸ size_decodeNat_le b

private theorem input_bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 ∧
    ∀ e ∈ i.2.1, (bitEncode e).length ≤ 4 * (x.length + 1) := by
  have hb : ∀ b (e : Edge), bitDecode b = some e → (bitEncode e).length / 4 ≤ b.length := by
    intro b e h
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
    obtain ⟨q, r, rfl, hq, hr⟩ := decoded_pair_parts hr
    obtain ⟨t, u, rfl, ht, hu⟩ := decoded_pair_parts hr
    have h₁ : e.1.size ≤ p.length + 1 := size_of_nat hp
    have h₂ : e.2.1.size ≤ q.length + 1 := size_of_nat hq
    have h₃ : e.2.2.1.size ≤ t.length + 1 := size_of_nat ht
    have h₄ : e.2.2.2.size ≤ u.length + 1 := size_of_nat hu
    simp only [edge_bits, List.length_append, length_delimit]
    omega
  obtain ⟨n, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨es, r, rfl, he, hr⟩ := decoded_pair_parts hr
  obtain ⟨b, k, rfl, hb', hk⟩ := decoded_pair_parts hr
  have hl₁ : i.2.1.length ≤ es.length := decoded_list_length_le he
  have hl₂ : i.2.2.1.size ≤ b.length + 1 := size_of_nat hb'
  have hl₃ : i.2.2.2.size ≤ k.length + 1 := size_of_nat hk
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, by omega, fun e hm => ?_⟩
  have hl := sum_le_of_decode (fun e : Edge => (bitEncode e).length / 4) hb he
  have hm' := (List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun e : Edge => (bitEncode e).length / 4) hm)).trans hl
  omega

private theorem cert_bound {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hf : DiameterSpanningSubgraphFeasible i) {rs : List Row} {fs : List Edge}
    (hm : Marked i.2.1 fs rs) (hc : cost fs ≤ i.2.2.1) {ps : List Entry}
    (hl : ps.length = i.1 * i.1)
    (hp : ∀ p ∈ ps, p.1 < i.1 ∧ p.2.1 < i.1 ∧ p.2.2.1 < i.1 ∧ p.2.2.2 ≤ i.2.2.2) :
    (bitEncode (rs, List.range i.1, ps)).length ≤ 300 * (x.length + 1) ^ 3 := by
  obtain ⟨he, hb, hk, hbits⟩ := input_bounds hx
  obtain ⟨heq, -, -, -, -, hr⟩ := hm
  have hn := vertex_bound hf
  let m := x.length + 1
  have hnm : i.1 ≤ 2 * m := by omega
  have small (a : ℕ) (ha : a < i.1) : a.size ≤ 2 * m :=
    Nat.size_le.mpr ((ha.trans_le hnm).trans Nat.lt_two_pow_self)
  have hrs : (bitEncode rs).length ≤ m * (2 * (16 * m) + 1) := by
    apply le_trans (length_encode_list_le rs (B := 16 * m) ?_)
    · have hlen := congrArg List.length heq
      rw [List.length_map] at hlen
      exact Nat.mul_le_mul_right _ (by omega)
    intro r h
    have hmem : r.1 ∈ i.2.1 := heq ▸ List.mem_map_of_mem (f := Prod.fst) h
    have := hbits r.1 hmem
    obtain ⟨hi, ha, hd, -⟩ := hr r h
    have := Nat.size_le_size (ha.trans hc)
    have := Nat.size_le_size (hd.trans hc)
    have hidx : r.2.1.size ≤ m := Nat.size_le.mpr (lt_trans (by omega : r.2.1 < m)
      Nat.lt_two_pow_self)
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hvs : (bitEncode (List.range i.1)).length ≤ 2 * m * (2 * (2 * m) + 1) :=
    (list_nat_encode_length_le _ _ fun a h => small a (List.mem_range.mp h)).trans
      (Nat.mul_le_mul_right _ (by simpa using hnm))
  have hps : (bitEncode ps).length ≤ 2 * m * (2 * m) * (2 * (16 * m) + 1) := by
    apply le_trans (length_encode_list_le ps (B := 16 * m) ?_)
    · rw [hl]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hnm hnm)
    intro p h
    obtain ⟨hu, hv, hd, ht⟩ := hp p h
    have := small _ hu
    have := small _ hv
    have := small _ hd
    have := Nat.size_le_size ht
    rw [edge_bits]
    omega
  change (delimit (bitEncode rs) ++ (delimit (bitEncode (List.range i.1)) ++
    bitEncode ps)).length ≤ 300 * m ^ 3
  simp only [List.length_append, length_delimit]
  have h1 : 1 ≤ m := by omega
  have h2 : m ≤ m ^ 2 := by nlinarith
  have h3 : m ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private theorem check_complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DiameterSpanningSubgraphFeasible i) :
    ∃ c : Cert, Check i c ∧ (bitEncode c).length ≤ 300 * (x.length + 1) ^ 3 := by
  obtain ⟨fs, hs, hc, h⟩ := hf
  obtain ⟨rs, hm⟩ := mark hs hw.2.1
  have hr := rows_of_marked hw hm hc
  obtain ⟨ps, hp, hl, hb⟩ := routes_exist hw hr (by rw [hm.2.1]; exact h)
  refine ⟨(rs, List.range i.1, ps), ⟨hw.2.2.1, hw.2.2.2, ?_, hr, ?_, hp⟩,
    cert_bound hx ⟨fs, hs, hc, h⟩ hm hc hl hb⟩
  · intro e he
    have hm : ends e ∈ endpoints i.2.1 := List.mem_map_of_mem he
    obtain ⟨hu, hv, hn, hd⟩ := hw.1.2 _ hm
    exact ⟨hu, hv, hn, hw.2.1 e he, fun f h eq => hd (List.mem_map.mpr ⟨f, h, eq⟩)⟩
  · refine ⟨?_, fun v hv => ?_⟩
    · by_cases hn : i.1 = 0
      · exact Or.inl hn
      · exact Or.inr ⟨0, List.mem_range.mpr (Nat.pos_of_ne_zero hn), rfl⟩
    · have hv' := List.mem_range.mp hv
      by_cases h : v + 1 = i.1
      · exact Or.inl h
      · exact Or.inr ⟨v + 1, List.mem_range.mpr (by omega), rfl⟩

/-! ### The verifier on arbitrary bit strings -/

private theorem verifier_exists : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨t, ht, h⟩ := testCheck
  let v : Bits × Bits → Bool := fun q => (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨v, ?_, ?_⟩
  · have hn := polyDecodable_nat
    have hp := polyDecodable_prod hn hn
    have ht' := polyDecodable_prod hn hp
    have he := polyDecodable_prod hn ht'
    have hi : PolyDecodable Inst :=
      polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list he) hp)
    have hc : PolyDecodable Cert := polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod he ht'))
      (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list he))
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have H := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp ht)
    refine polyFromRaw H ?_
    rintro ⟨x, w⟩
    have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := Inst) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, h (pack_decode hx hw)]

/-- **DIAMETER SPANNING SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem diameterSpanningSubgraph_mem_NP :
    diameterSpanningSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, h⟩ := verifier_exists
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [diameterSpanningSubgraphDec, hx, h]
  | some i =>
    simp only [diameterSpanningSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (h _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (h _ _).mp hw
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph
