/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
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

`Reads` and `Tests` compose the frame loops on the original encodings. In particular, strict
order is checked by pairing each frame with its successor, not by sorting on the machine.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory TransitiveSubgraph
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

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

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A raw operation that sends any encoding of `x` to an encoding of `f x`. -/
private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ {u x}, bitDecode u = some x → bitDecode (g u) = some (f x)

/-- The test is polynomial on all strings; decoding is checked separately at the outer boundary. -/
private def Tests (p : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ {u x}, bitDecode u = some x → (g u = true ↔ p x)

private theorem pack_decodes {u v : Bits} {x : α} {y : β} (hx : bitDecode u = some x)
    (hy : bitDecode v = some y) : bitDecode (delimit u ++ v) = some (x, y) := by
  change (match undelimit (delimit u ++ v) with
    | none => none
    | some (p, q) => match bitDecode p, bitDecode q with
      | some a, some b => some (a, b)
      | _, _ => none) = some (x, y)
  simp only [undelimit_delimit, hx, hy]

private theorem Reads.self (α : Type) [BitstringEncoding α] : Reads (fun x : α => x) :=
  ⟨fun u => u, polyDecode polyEncode, fun h => h⟩

private theorem Reads.zero : Reads (fun _ : α => (0 : ℕ)) :=
  ⟨fun _ => [], polyConst [], fun _ => rfl⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun hu => (decode_pair_fields (h hu)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun hu => (decode_pair_fields (h hu)).2⟩

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun x => (f x, g x)) := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, k⟩ := hg
  exact ⟨_, polyPack hp hq, fun hu => pack_decodes (h hu) (k hu)⟩

private theorem Reads.outer {f : α → β} (hf : Reads f) (γ : Type) [BitstringEncoding γ] :
    Reads (fun x : α × γ => f x.1) := by
  obtain ⟨_, hp, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hp, fun hu => h (decode_pair_fields hu).1⟩

private theorem Tests.and {p q : α → Prop} (hp : Tests p) (hq : Tests q) :
    Tests (fun x => p x ∧ q x) := by
  obtain ⟨_, ha, h⟩ := hp
  obtain ⟨_, hb, k⟩ := hq
  exact ⟨_, combine Bool.and ha hb, fun hu => by rw [Bool.and_eq_true, h hu, k hu]⟩

private theorem Tests.or {p q : α → Prop} (hp : Tests p) (hq : Tests q) :
    Tests (fun x => p x ∨ q x) := by
  obtain ⟨_, ha, h⟩ := hp
  obtain ⟨_, hb, k⟩ := hq
  exact ⟨_, combine Bool.or ha hb, fun hu => by rw [Bool.or_eq_true, h hu, k hu]⟩

private theorem Tests.not {p : α → Prop} (hp : Tests p) : Tests (fun x => ¬p x) := by
  obtain ⟨_, ha, h⟩ := hp
  exact ⟨_, polyNotB ha, fun hu => by simp [← h hu]⟩

private theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x < g x) := by
  obtain ⟨_, ha, h⟩ := hf
  obtain ⟨_, hb, k⟩ := hg
  exact ⟨_, polyNatLt ha hb, fun hu => by rw [decide_eq_true_eq, Option.some.inj (h hu),
    Option.some.inj (k hu)]⟩

private theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x = g x) := by
  obtain ⟨_, ha, h⟩ := hf
  obtain ⟨_, hb, k⟩ := hg
  exact ⟨_, polyNatEq ha hb, fun hu => by rw [decide_eq_true_eq, Option.some.inj (h hu),
    Option.some.inj (k hu)]⟩

private theorem Reads.all {l : α → Rows} {p : α × Row → Prop} (hl : Reads l) (hp : Tests p) :
    Tests (fun x => ∀ a ∈ l x, p (x, a)) := by
  classical
  obtain ⟨_, ha, h⟩ := hl
  obtain ⟨g, hb, k⟩ := hp
  let test := fun u v => g (delimit u ++ v)
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hb) hi ha, ?_⟩
  intro u x hu
  rw [allF_decode (Q := fun a => decide (p (x, a))) (h hu) (fun v a hv =>
    Bool.eq_iff_iff.mpr ((k (pack_decodes hu hv)).trans decide_eq_true_iff.symm))]
  simp

private theorem Reads.any {l : α → Rows} {p : α × Row → Prop} (hl : Reads l) (hp : Tests p) :
    Tests (fun x => ∃ a ∈ l x, p (x, a)) := by
  classical
  simpa only [not_forall, not_not, exists_prop] using (hl.all hp.not).not

private theorem Reads.mem {a : α → Row} {l : α → Rows} (ha : Reads a) (hl : Reads l) :
    Tests (fun x => a x ∈ l x) := by
  have b := (Reads.self (α × Row)).snd
  have c := ha.outer Row
  have t := hl.any ((c.fst.eq b.fst).and (c.snd.eq b.snd))
  have he (x : Row) (xs : Rows) : (∃ y ∈ xs, x = y) ↔ x ∈ xs := by
    exact ⟨fun ⟨_, hy, hxy⟩ => hxy.symm ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  simpa only [← Prod.ext_iff, he] using t

private theorem Reads.count {l : α → Rows} {f : α → ℕ} (hl : Reads l) (hf : Reads f) :
    Tests (fun x => (l x).length = f x) := by
  obtain ⟨_, ha, h⟩ := hl
  obtain ⟨_, hb, k⟩ := hf
  exact ⟨_, polyFrameCountEq hb ha, fun hu => by rw [frameCountEq_decode (h hu),
    decide_eq_true_eq, Option.some.inj (k hu)]⟩

private theorem Reads.atLeast {l : α → Rows} {f : α → ℕ} (hl : Reads l) (hf : Reads f) :
    Tests (fun x => f x ≤ (l x).length) := by
  have ht : Tests (fun x => f x < (l x).length) := by
    obtain ⟨_, ha, h⟩ := hl
    obtain ⟨_, hb, k⟩ := hf
    exact ⟨_, polyFrameLt hb ha, fun hu => by rw [frameLt_decode (h hu), decide_eq_true_eq,
      Option.some.inj (k hu)]⟩
  simpa only [le_iff_lt_or_eq, eq_comm (a := List.length _)] using ht.or (hl.count hf)

/-- Compare two lists frame by frame. The loop checks equality of lengths as well. -/
private theorem Reads.zip {l m : α → Rows} {p : Row × Row → Prop} (hl : Reads l) (hm : Reads m)
    (hp : Tests p) : Tests (fun x => List.Forall₂ (fun a b => p (a, b)) (l x) (m x)) := by
  classical
  obtain ⟨_, ha, h⟩ := hl
  obtain ⟨_, hb, k⟩ := hm
  obtain ⟨g, hg, t⟩ := hp
  let test := fun (_ u v : Bits) => g (delimit u ++ v)
  have ht := (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)).comp hg
  refine ⟨_, polyAll2 (P := test) ht (polyConst []) ha hb, ?_⟩
  intro u x hu
  rw [all2_decode (Q := fun a b => decide (p (a, b))) (h hu) (k hu) (fun _ _ _ _ hv hw =>
    Bool.eq_iff_iff.mpr ((t (pack_decodes hv hw)).trans decide_eq_true_iff.symm))]
  simp [List.forall₂_iff_zip, Prod.forall]

private theorem Reads.sameLength {l m : α → Rows} (hl : Reads l) (hm : Reads m) :
    Tests (fun x => (l x).length = (m x).length) := by
  have a := (Reads.self (Row × Row)).fst.fst
  simpa [List.forall₂_iff_zip] using hl.zip hm (a.eq a)

/-- Shift by one frame after adjoining the upper bound. This works also on the empty list. -/
private theorem Reads.shift {l : α → Rows} {n : α → ℕ} (hl : Reads l) (hn : Reads n) :
    Reads (fun x => (l x ++ [(n x, 0)]).tail) := by
  obtain ⟨a, ha, h⟩ := hl
  obtain ⟨b, hb, k⟩ := hn.pair Reads.zero
  refine ⟨_, (polyAppend ha (hb.comp polyDelimit)).comp polyAfterFrame, ?_⟩
  intro u x hu
  have hx := h hu
  change (undelimitBlocks (a u)).bind (List.mapM bitDecode) = some (l x) at hx
  obtain ⟨ps, hps, hmap⟩ := Option.bind_eq_some_iff.mp hx
  have hraw : a u ++ delimit (b u) = ((ps ++ [b u]).map delimit).flatten := by
    simp [blocks_decode_sound hps]
  have ht (ws : List Bits) : afterFrame (ws.map delimit).flatten = (ws.tail.map delimit).flatten :=
    by cases ws <;> simp
  change (undelimitBlocks (afterFrame (a u ++ delimit (b u)))).bind (List.mapM bitDecode) = _
  rw [hraw, ht, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
  have hd {δ : Type} (ys : List δ) : ys.tail = ys.drop 1 := by cases ys <;> rfl
  simp only [hd]
  exact List.forall₂_drop 1 (List.rel_append (List.mapM_eq_some_iff_forall₂.mp hmap)
    (.cons (k hu) .nil))

private theorem Reads.order {δ : Type} [LinearOrder δ] (key : Row → δ)
    {l : α → Rows} {n : α → ℕ} (hl : Reads l) (hn : Reads n)
    (ht : Tests (fun a : Row × Row => key a.1 < key a.2)) :
    Tests (fun x => ordered key (l x) (n x)) := by
  simp only [ordered, ← List.isChain_iff_pairwise, List.isChain_map]
  simp only [List.isChain_iff_forall₂, List.dropLast_concat]
  exact hl.zip (hl.shift hn) ht

end Frames

private theorem tests_accepts : Tests accepts := by
  have x := Reads.self Input
  have n := x.fst.fst
  have e := x.fst.snd.fst
  have k := x.fst.snd.snd
  have s := x.snd.fst
  have f := x.snd.snd.fst
  have r := x.snd.snd.snd
  have a := (Reads.self (Input × Row)).snd
  have b := (Reads.self ((Input × Row) × Row)).snd
  have aa := a.outer Row
  have ff := (f.outer Row).outer Row
  have u := (Reads.self (Row × Row)).fst
  have v := (Reads.self (Row × Row)).snd
  have first := u.fst.lt v.fst
  have lex : Tests (fun q : Row × Row => toLex q.1 < toLex q.2) := by
    simpa only [Prod.Lex.toLex_lt_toLex] using first.or ((u.fst.eq v.fst).and (u.snd.lt v.snd))
  have bounds := e.all ((a.fst.lt (n.outer Row)).and
    ((a.snd.lt (n.outer Row)).and (a.fst.eq a.snd).not))
  have closed := f.all ((f.outer Row).all ((aa.snd.eq b.fst).not.or
    ((aa.fst.pair b.snd).mem ff)))
  have step := (r.outer Row).any ((b.snd.lt aa.snd).and
    (((aa.fst.pair b.fst).mem ff).or ((b.fst.pair aa.fst).mem ff)))
  have ranks := r.all ((a.fst.eq Reads.zero).or step)
  exact bounds.and <| (Reads.zero.lt k).and <|
    (s.order toLex n lex).and <| (s.sameLength e).and <| (s.all (a.mem (e.outer Row))).and <|
    (f.order toLex n lex).and <| (f.all (a.mem (e.outer Row))).and <| (f.atLeast k).and <|
    closed.and <| (r.count n).and <| (r.order Prod.fst n first).and ranks

/-- Reject either failed parse before applying the test on raw fields. -/
private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accepts (i, c) := by
  obtain ⟨g, hg, h⟩ := tests_accepts
  let v := fun p : Bits × Bits => (bitDecode (α := TransitiveSubgraphInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && g (delimit p.1 ++ p.2)
  refine ⟨v, ?_, ?_⟩
  · have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows polyDecodable_nat)
    have cert := polyDecodable_prod rows (polyDecodable_prod rows rows)
    have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
    have left := polyFirstFrame.comp unpack
    have right := polyAfterFrame.comp unpack
    have raw := combine Bool.and (combine Bool.and (inst _ left) (cert _ right))
      ((polyPack left right).comp hg)
    refine polyFromRaw raw ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := TransitiveSubgraphInstance) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, h (pack_decodes hx hw)]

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
  refine le_trans (b := l.length * (12 * m + 9)) ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.mp hb
    have h₁ := Nat.size_le.mpr a.1.lt_two_pow_self
    have h₂ := Nat.size_le.mpr a.2.lt_two_pow_self
    have := ih ht
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.succ_mul l.length]
    omega

private theorem complete {x : Bits} {i : TransitiveSubgraphInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : ConnectedTransitiveSubgraphFeasible i) :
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
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 128 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := TransitiveSubgraphInstance) x with
  | none => simp [connectedTransitiveSubgraphDec, hx, spec]
  | some i =>
    simp only [connectedTransitiveSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, hc⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl,
        (spec _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, h⟩ := (spec _ _).mp hw
      have := Option.some.inj (hx.symm.trans hj)
      subst j
      exact sound h

end MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph
