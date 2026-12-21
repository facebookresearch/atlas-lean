/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PerfectHPackingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PERFECT H-PACKING belongs to NP

Label every vertex by a block and a position in the pattern. Require each used block to
contain every position exactly once, and check the pattern edges within it. Counting the
resulting bijection proves divisibility without a multiplication in the verifier.

Although the vertex count is binary, each copy uses an edge. The endpoints in the input
therefore bound the number of blocks, even when the fixed pattern has isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open PartitionIntoIsomorphicSubgraphs
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Certificate := Edges × List Row

variable {n m q : ℕ} {es hs : Edges}

/-- Adjacency as an undirected edge-list search. -/
private def linked (es : Edges) (a b : ℕ) : Bool :=
  es.any fun e => (decide (a = e.1) && decide (b = e.2)) ||
    (decide (b = e.1) && decide (a = e.2))

private theorem linked_iff (es : Edges) (a b : ℕ) :
    linked es a b = true ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  simp only [linked, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y⟩, h, hxy⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

/-- The row keys, followed by `n`, strictly increase. Comparing the shifted lists also
rejects an empty table. -/
private def ordered (n : ℕ) (rs : List Row) : Bool :=
  let next := rs.tail ++ [(n, 0, 0)]
  decide (rs.length = next.length) && (rs.zip next).all fun p => decide (p.1.1 < p.2.1)

private theorem ordered_iff {rs : List Row} (hlen : rs.length = n) :
    ordered n rs = true ↔ 0 < n ∧ rs.map Prod.fst = List.range n := by
  cases rs with
  | nil => simp [ordered, ← hlen]
  | cons a t =>
    have hn : 0 < n := by simp [← hlen]
    have h : ordered n (a :: t) = true ↔
        ((a :: t).map Prod.fst ++ [n]).Pairwise (· < ·) := by
      change _ ↔ ((a :: t).map Prod.fst ++ [(n, 0, 0).1]).Pairwise (· < ·)
      rw [← List.map_singleton (f := Prod.fst), ← List.map_append,
        ← List.isChain_iff_pairwise, List.isChain_map,
        List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
      simp [ordered]
    rw [h, and_iff_right hn]
    constructor
    · intro hp
      obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp hp
      have hsub := List.subperm_of_subset (hp.imp ne_of_lt) fun v hv =>
        List.mem_range.mpr (hb v hv n (by simp))
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim)
        hp List.pairwise_lt_range (hsub.perm_of_length_le (by simp [← hlen]))
    · intro he
      rw [he, ← List.range_succ]
      exact List.pairwise_lt_range

/-- Rows in the same block must have distinct positions for distinct vertices, and the
prescribed edges must be present. Extra edges are allowed. -/
private def compatible (hs es : Edges) (r s : Row) : Bool :=
  !decide (r.2.1 = s.2.1) ||
    ((!decide (r.2.2 = s.2.2) || decide (r.1 = s.1)) &&
      (!linked hs r.2.2 s.2.2 || linked es r.1 s.1))

private theorem compatible_iff (r s : Row) : compatible hs es r s = true ↔
    (r.2.1 = s.2.1 → (r.2.2 = s.2.2 → r.1 = s.1) ∧
      (linked hs r.2.2 s.2.2 = true → linked es r.1 s.1 = true)) := by
  simp only [compatible, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq, ← Bool.not_eq_true]
  tauto

private def covers (m : ℕ) (rs : List Row) (r : Row) : Bool :=
  (List.range m).all fun j => rs.any fun s =>
    decide (r.2.1 = s.2.1) && decide (j = s.2.2)

private def check (m : ℕ) (hs : Edges) (n : ℕ) (es cs : Edges) (rs : List Row) : Bool :=
  GraphColoring.Verification.ok n n es cs && decide (rs.length = n) && ordered n rs &&
    rs.all fun r => decide (r.2.2 < m) && covers m rs r && rs.all (compatible hs es r)

/-- A bijection with block-position pairs that carries pattern edges back to graph edges. -/
private def Preserves (hs es : Edges) (e : Fin n ≃ Fin q × Fin m) : Prop :=
  ∀ u v, (e u).1 = (e v).1 → (edgeGraph m hs).Adj (e u).2 (e v).2 →
    (edgeGraph n es).Adj u v

private theorem packing_of_labels (hH : ValidPattern m hs) (hq : 0 < q)
    (hw : GraphColoring.WellFormed (n, es, n)) (e : Fin n ≃ Fin q × Fin m)
    (he : Preserves hs es e) :
    WellFormed (withPattern m hs (n, es)) ∧
      PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs (n, es)) := by
  have hn : n = q * m := by simpa using Fintype.card_congr e
  refine ⟨⟨hw, hH.1, q, hq, hn⟩, q, hq, fun v => (e v).1, fun k => ?_⟩
  let f : Fin m → {v : Fin n // (e v).1 = k} := fun j => ⟨e.symm (k, j), by simp⟩
  refine ⟨⟨f, ?_⟩, ?_, ?_⟩
  · intro i j hij
    refine he (e.symm (k, i)) (e.symm (k, j)) (by simp) ?_
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hij
  · intro i j hij
    exact (Prod.mk.inj (e.symm.injective (congrArg Subtype.val hij))).2
  · rintro ⟨v, hv⟩
    change (e v).1 = k at hv
    refine ⟨(e v).2, Subtype.ext ?_⟩
    change e.symm (k, (e v).2) = v
    rw [← hv]
    exact e.symm_apply_apply v

private theorem sound (hH : ValidPattern m hs) {cs : Edges} {rs : List Row}
    (h : check m hs n es cs rs = true) :
    WellFormed (withPattern m hs (n, es)) ∧
      PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs (n, es)) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, covers,
    List.mem_range, List.any_eq_true, compatible_iff] at h
  obtain ⟨⟨⟨hgc, hl⟩, ho⟩, hr⟩ := h
  obtain ⟨hn, hk⟩ := (ordered_iff hl).mp ho
  have hrow : ∀ v : Fin n, ∃ r ∈ rs, r.1 = v.val := fun v =>
    List.mem_map.mp (hk.symm ▸ List.mem_range.mpr v.isLt : v.val ∈ rs.map Prod.fst)
  choose R hR hkey using hrow
  let b : Fin n → ℕ := fun v => (R v).2.1
  let idx := Fintype.equivFin (Set.range b)
  let f : Fin n → Fin (Fintype.card (Set.range b)) × Fin m := fun v =>
    (idx (Set.rangeFactorization b v), ⟨(R v).2.2, (hr _ (hR v)).1.1⟩)
  have hb (u v : Fin n) : (f u).1 = (f v).1 ↔ (R u).2.1 = (R v).2.1 := by
    simp [f, idx.injective.eq_iff, Subtype.ext_iff, Set.rangeFactorization, b]
  have hi : Function.Injective f := by
    intro u v huv
    have hpair := (hr _ (hR u)).2 _ (hR v) ((hb u v).mp (congrArg Prod.fst huv))
    exact Fin.ext ((hkey u).symm.trans ((hpair.1 (congrArg Fin.val (congrArg Prod.snd huv))).trans
      (hkey v)))
  have hs' : Function.Surjective f := by
    rintro ⟨k, j⟩
    obtain ⟨u, hu⟩ := (idx.symm k).property
    have hku : (f u).1 = k := by
      change idx (Set.rangeFactorization b u) = k
      exact idx.eq_symm_apply.mp (Subtype.ext hu)
    obtain ⟨s, hs, hbs, hjs⟩ := (hr _ (hR u)).1.2 j.val j.isLt
    have hsn : s.1 < n := by
      rw [← List.mem_range, ← hk]
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    let v : Fin n := ⟨s.1, hsn⟩
    have hv : R v = s := List.inj_on_of_nodup_map (hk.symm ▸ List.nodup_range)
      (hR v) hs (hkey v)
    refine ⟨v, Prod.ext (((hb v u).mpr ?_).trans hku) (Fin.ext ?_)⟩
    · rw [hv, hbs]
    · change (R v).2.2 = j.val
      rw [hv, hjs]
  have hq : 0 < Fintype.card (Set.range b) :=
    Fintype.card_pos_iff.mpr ⟨Set.rangeFactorization b ⟨0, hn⟩⟩
  refine packing_of_labels hH hq (GraphColoring.Verification.sound hgc).1
    (Equiv.ofBijective f ⟨hi, hs'⟩) ?_
  intro u v huv hij
  have hp := (hr _ (hR u)).2 _ (hR v) ((hb u v).mp huv)
  refine ⟨fun h => hij.ne (by rw [h]), ?_⟩
  apply (linked_iff es u.val v.val).mp
  rw [← hkey u, ← hkey v]
  exact hp.2 ((linked_iff _ _ _).mpr hij.2)

/-! ## Constructing a small table from a packing -/

private theorem pattern_edge (hH : ValidPattern m hs) : ∃ i j, (edgeGraph m hs).Adj i j := by
  obtain ⟨c, hc⟩ := hH.2
  obtain ⟨i, j, hi, hj, hne⟩ := (Set.one_lt_ncard_iff (s := c.supp)).mp (by omega)
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
    (((c.mem_supp_iff i).mp hi).trans ((c.mem_supp_iff j).mp hj).symm)
  cases p with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨_, _, h⟩

/-- Picking one endpoint of a fixed pattern edge in each block injects the blocks into
vertices mentioned in the input. -/
private theorem block_bound (hH : ValidPattern m hs) (e : Fin n ≃ Fin q × Fin m)
    (he : Preserves hs es e) : q ≤ 2 * es.length := by
  obtain ⟨i, j, hij⟩ := pattern_edge hH
  let vs := es.flatMap fun a => [a.1, a.2]
  have hv (k : Fin q) : (e.symm (k, i)).val ∈ vs.toFinset := by
    have h := he (e.symm (k, i)) (e.symm (k, j)) (by simp) (by simpa using hij)
    rw [List.mem_toFinset, List.mem_flatMap]
    rcases h.2 with h' | h'
    · exact ⟨_, h', by simp⟩
    · exact ⟨_, h', by simp⟩
  have hinj : Function.Injective (fun k : Fin q => (⟨_, hv k⟩ : ↥vs.toFinset)) := by
    intro k l h
    exact (Prod.mk.inj (e.symm.injective (Fin.ext (congrArg Subtype.val h)))).1
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact h.trans ((List.toFinset_card_le vs).trans (by simp [vs, List.length_flatMap, mul_comm]))

private theorem labels_of_packing
    (h : PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs (n, es))) :
    ∃ q, 0 < q ∧ ∃ e : Fin n ≃ Fin q × Fin m, Preserves hs es e := by
  classical
  obtain ⟨q, hq, P, hP⟩ := h
  change Fin n → Fin q at P
  change ∀ k, ∃ φ : edgeGraph m hs →g (edgeGraph n es).induce {v | P v = k},
    Function.Bijective φ at hP
  choose φ hφ using hP
  let L (k : Fin q) : Fin m ≃ {v // P v = k} := Equiv.ofBijective (φ k) (hφ k)
  let e := (Equiv.sigmaFiberEquiv P).symm.trans
    ((Equiv.sigmaCongrRight fun k => (L k).symm).trans (Equiv.sigmaEquivProd _ _))
  refine ⟨q, hq, e, ?_⟩
  intro u v huv hij
  have h : (edgeGraph n es).Adj (e.symm ((e u).1, (e u).2)) (e.symm ((e u).1, (e v).2)) :=
    (φ (e u).1).map_rel hij
  rwa [show ((e u).1, (e u).2) = e u from rfl, huv, Prod.mk.eta, e.symm_apply_apply,
    e.symm_apply_apply] at h

private def table (e : Fin n ≃ Fin q × Fin m) : List Row :=
  List.ofFn fun v => (v.val, (e v).1.val, (e v).2.val)

private theorem table_passes (hH : ValidPattern m hs) (hn : 0 < n) {cs : Edges}
    (hg : GraphColoring.Verification.ok n n es cs = true) (e : Fin n ≃ Fin q × Fin m)
    (he : Preserves hs es e) : check m hs n es cs (table e) = true := by
  have hl : (table e).length = n := by simp [table]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ordered_iff hl, List.all_eq_true,
    covers, List.mem_range, List.any_eq_true, compatible_iff]
  refine ⟨⟨⟨hg, hl⟩, hn, ?_⟩, ?_⟩
  · apply List.ext_getElem (by simp [hl])
    intro i hi hi'
    simp [table]
  intro r hr
  obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hr
  refine ⟨⟨(e u).2.isLt, ?_⟩, ?_⟩
  · intro j hj
    refine ⟨_, List.mem_ofFn.mpr ⟨e.symm ((e u).1, ⟨j, hj⟩), rfl⟩, ?_⟩
    simp
  intro s hst hk
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hst
  have hkey : (e u).1 = (e v).1 := Fin.ext hk
  refine ⟨fun h => congrArg Fin.val (e.injective (Prod.ext hkey (Fin.ext h))), ?_⟩
  intro h
  have ha := (linked_iff _ _ _).mp h
  have hne : (e u).2 ≠ (e v).2 := by
    rcases ha with ha | ha
    · exact fun h => (hH.1.2 _ ha).2.2.1 (congrArg Fin.val h)
    · exact fun h => (hH.1.2 _ ha).2.2.1 (congrArg Fin.val h.symm)
  exact (linked_iff _ _ _).mpr (he u v hkey ⟨hne, ha⟩).2

private theorem table_size (e : Fin n ≃ Fin q × Fin m) :
    (bitEncode (table e)).length ≤ n * (10 * (n + q + m) + 5) := by
  suffices ∀ rs : List Row, (∀ r ∈ rs, r.1 < n ∧ r.2.1 < q ∧ r.2.2 < m) →
      (bitEncode rs).length ≤ rs.length * (10 * (n + q + m) + 5) by
    simpa only [table, List.length_ofFn] using this (table e) (by
      intro r hr
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨v.isLt, (e v).1.isLt, (e v).2.isLt⟩)
  intro rs h
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨hv, hk, hj⟩ := h r List.mem_cons_self
    have h₁ : r.1.size ≤ n := Nat.size_le.mpr (hv.trans Nat.lt_two_pow_self)
    have h₂ : r.2.1.size ≤ q := Nat.size_le.mpr (hk.trans Nat.lt_two_pow_self)
    have h₃ : r.2.2.size ≤ m := Nat.size_le.mpr (hj.trans Nat.lt_two_pow_self)
    have ht := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.succ_mul rs.length]
    omega

private theorem complete (hH : ValidPattern m hs) {x : List Bool}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (withPattern m hs (n, es)))
    (hf : PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs (n, es))) :
    ∃ cs rs, check m hs n es cs rs = true ∧
      (bitEncode (cs, rs)).length ≤ 200 * ((m + 1) * (x.length + 1)) ^ 2 := by
  obtain ⟨q, hq, e, he⟩ := labels_of_packing hf
  have hn : n = q * m := by simpa using Fintype.card_congr e
  obtain ⟨i, _, _⟩ := pattern_edge hH
  have hpos : 0 < n := hn.symm ▸ Nat.mul_pos hq (Nat.zero_lt_of_lt i.isLt)
  have hc : GraphColoring.GraphColoringFeasible (n, es, n) :=
    ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
  obtain ⟨cs, hg, hl, hb⟩ := GraphColoring.Verification.complete (es := es) hw.1 hc
  refine ⟨cs, table e, table_passes hH hpos hg e he, ?_⟩
  let B := (m + 1) * (x.length + 1)
  have hE := decoded_snd_list_length_le hx
  have hq' := block_bound hH e he
  have hm : m ≤ B := by unfold B; nlinarith
  have hB : x.length + 1 ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have hn' : n ≤ 2 * B := by unfold B; nlinarith
  have ht : (bitEncode (table e)).length ≤ 2 * B * (50 * B + 5) :=
    (table_size e).trans (Nat.mul_le_mul hn' (by omega))
  have hcs : (bitEncode cs).length ≤ B * (12 * B + 3) :=
    (GraphColoring.Verification.witness_length_le cs _ hb).trans (Nat.mul_le_mul (by omega)
      (by omega))
  change (delimit (bitEncode cs) ++ bitEncode (table e)).length ≤ 200 * B ^ 2
  rw [List.length_append, length_delimit]
  nlinarith

/-! ## Reading the certificate with polynomial-time frame loops

Each loop receives a context followed by one item. Graph colouring with `n` colours
checks input simplicity; the identity colouring works for any simple input graph.
The fixed pattern and its list of positions are constants of the machine.
-/

private abbrev Bits := List Bool

private def block (r : Bits) := firstFrame (afterFrame r)
private def pos (r : Bits) := afterFrame (afterFrame r)

private def edgeTest (c a : Bits) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame a)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame a))) ||
  (decide (decodeNat (afterFrame c) = decodeNat (firstFrame a)) &&
    decide (decodeNat (firstFrame c) = decodeNat (afterFrame a)))

private def edgeSearch (E x y : Bits) := anyF edgeTest (delimit x ++ y) E

private def pairTest (hs : Edges) (c s : Bits) : Bool :=
  let r := firstFrame c
  !decide (decodeNat (block r) = decodeNat (block s)) ||
    ((!decide (decodeNat (pos r) = decodeNat (pos s)) ||
      decide (decodeNat (firstFrame r) = decodeNat (firstFrame s))) &&
    (!edgeSearch (bitEncode hs) (pos r) (pos s) ||
      edgeSearch (afterFrame c) (firstFrame r) (firstFrame s)))

private def slotTest (c s : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (block s)) &&
    decide (decodeNat (afterFrame c) = decodeNat (pos s))

private def hasSlot (c j : Bits) : Bool :=
  anyF slotTest (delimit (firstFrame c) ++ j) (afterFrame c)

private def rowTest (m : ℕ) (hs : Edges) (c r : Bits) : Bool :=
  decide (decodeNat (pos r) < decodeNat (bitEncode m)) &&
    allF hasSlot (delimit (block r) ++ afterFrame c) (bitEncode (List.range m)) &&
    allF (pairTest hs) (delimit r ++ firstFrame c) (afterFrame c)

private def keyTest (_ r s : Bits) :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame s))

private def raw (m : ℕ) (hs : Edges) (N E C R : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C &&
    frameCountEq N R && all2 keyTest [] R (afterFrame R ++ delimit (delimit N ++ [false])) &&
    allF (rowTest m hs) (delimit E ++ R) R

private def verify (m : ℕ) (hs : Edges) (p : Bits × Bits) : Bool :=
  (bitDecode (α := PerfectHPackingInstance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome &&
    raw m hs (firstFrame p.1) (afterFrame p.1) (firstFrame p.2) (afterFrame p.2)

private theorem fields {a : Bits} {r : Row} (h : bitDecode a = some r) :
    decodeNat (firstFrame a) = r.1 ∧ decodeNat (block a) = r.2.1 ∧ decodeNat (pos a) = r.2.2 := by
  obtain ⟨hv, hrest⟩ := decode_pair_fields h
  obtain ⟨hk, hj⟩ := decode_pair_fields hrest
  exact ⟨Option.some.inj hv, Option.some.inj hk, Option.some.inj hj⟩

private theorem edgeSearch_eq {E : Bits} (hE : bitDecode E = some es) (x y : Bits) :
    edgeSearch E x y = linked es (decodeNat x) (decodeNat y) := by
  refine anyF_decode hE ?_
  intro a e ha
  obtain ⟨hf, hs⟩ := decode_pair_fields ha
  simp only [edgeTest, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj hf, Option.some.inj hs]

private theorem pairTest_eq {E a b : Bits} {r s : Row} (hE : bitDecode E = some es)
    (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    pairTest hs (delimit a ++ E) b = compatible hs es r s := by
  obtain ⟨h₁, h₂, h₃⟩ := fields ha
  obtain ⟨g₁, g₂, g₃⟩ := fields hb
  simp only [pairTest, firstFrame_delimit, afterFrame_delimit, edgeSearch_eq hE,
    edgeSearch_eq (bitDecode_bitEncode hs), h₁, h₂, h₃, g₁, g₂, g₃, compatible]

private theorem rowTest_eq {E R a : Bits} {rs : List Row} {r : Row}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) (ha : bitDecode a = some r) :
    rowTest m hs (delimit E ++ R) a =
      (decide (r.2.2 < m) && covers m rs r && rs.all (compatible hs es r)) := by
  have hm : decodeNat (bitEncode m) = m := Option.some.inj (bitDecode_bitEncode m)
  simp only [rowTest, firstFrame_delimit, afterFrame_delimit, hm, (fields ha).2.2]
  rw [allF_decode hR fun b s hb => pairTest_eq (hs := hs) hE ha hb]
  congr 2
  refine allF_decode (bitDecode_bitEncode (List.range m)) ?_
  intro j k hj
  simp only [hasSlot, firstFrame_delimit, afterFrame_delimit]
  refine anyF_decode hR ?_
  intro b s hb
  simp only [slotTest, firstFrame_delimit, afterFrame_delimit, (fields ha).2.1,
    Option.some.inj hj, (fields hb).2.1, (fields hb).2.2]

/-- Drop the first row and append the upper bound as the last comparison key.
This works on arbitrary decodable frames, not just on canonical encodings. -/
private theorem next_rows {R : Bits} {rs : List Row} (hR : bitDecode R = some rs) (N : Bits) :
    bitDecode (afterFrame R ++ delimit (delimit N ++ [false])) =
      some (rs.tail ++ [(decodeNat N, 0, 0)]) := by
  obtain ⟨xs, hx, hxs⟩ := Option.bind_eq_some_iff.mp hR
  have htail : afterFrame R = (xs.tail.map delimit).flatten := by
    rw [blocks_decode_sound hx]
    cases xs <;> simp [afterFrame_delimit]
  have hlast : bitDecode (α := Row) (delimit N ++ [false]) = some (decodeNat N, 0, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  let ys := xs.tail ++ [delimit N ++ [false]]
  have he : afterFrame R ++ delimit (delimit N ++ [false]) = (ys.map delimit).flatten := by
    simp [ys, htail]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
  exact List.rel_append (by cases List.mapM_eq_some_iff_forall₂.mp hxs <;> simp_all only
    [List.tail_cons, List.tail_nil, List.Forall₂.nil]) (.cons hlast .nil)

private theorem raw_eq {N E C R : Bits} {cs : Edges} {rs : List Row}
    (hN : bitDecode N = some n) (hE : bitDecode E = some es)
    (hC : bitDecode C = some cs) (hR : bitDecode R = some rs) :
    raw m hs N E C R = check m hs n es cs rs := by
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit N ++ (delimit E ++ N)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]
  have hkey (a b : Bits) (r s : Row) (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
      keyTest [] a b = decide (r.1 < s.1) := by rw [keyTest, (fields ha).1, (fields hb).1]
  simp only [raw, GraphColoring.Verification.gcCheck, hg, hC, check, ordered,
    frameCountEq_decode hR, all2_decode hR (next_rows hR N) hkey, Option.some.inj hN]
  rw [allF_decode hR fun a r ha => rowTest_eq (m := m) (hs := hs) hE hR ha]

private theorem verify_eq {x w : Bits} {cs : Edges} {rs : List Row}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some (cs, rs)) :
    verify m hs (x, w) = check m hs n es cs rs := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hC, hR⟩ := decode_pair_fields hw
  simp [verify, hx, hw, raw_eq hN hE hC hR]

/-! ## Polynomial time and NP membership -/

private theorem polyEdgeSearch {E X Y : Bits → Bits} (hE : IsPolyTime E) (hX : IsPolyTime X)
    (hY : IsPolyTime Y) : IsPolyTime fun z => edgeSearch (E z) (X z) (Y z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  refine polyAnyF (P := edgeTest) ?_ (polyPack hX hY) hE
  exact combine Bool.or
    (combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a)))
    (combine Bool.and (polyNatEq (f.comp a) (a.comp f)) (polyNatEq (f.comp f) (a.comp a)))

private theorem polyRowTest (m : ℕ) (hs : Edges) :
    IsPolyTime fun z => rowTest m hs (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have b : IsPolyTime block := a.comp f
  have p : IsPolyTime pos := a.comp a
  have hp : IsPolyTime fun z => pairTest hs (firstFrame z) (afterFrame z) := by
    have r := f.comp f
    exact combine Bool.or (polyNotB (polyNatEq (r.comp b) (a.comp b))) (combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq (r.comp p) (a.comp p)))
        (polyNatEq (r.comp f) (a.comp f)))
      (combine Bool.or (polyNotB (polyEdgeSearch (polyConst (bitEncode hs)) (r.comp p) (a.comp p)))
        (polyEdgeSearch (f.comp a) (r.comp f) (a.comp f))))
  have ht : IsPolyTime fun z => slotTest (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp b)) (polyNatEq (f.comp a) (a.comp p))
  have hslot : IsPolyTime fun z => hasSlot (firstFrame z) (afterFrame z) :=
    polyAnyF ht (polyPack (f.comp f) a) (f.comp a)
  exact combine Bool.and (combine Bool.and (polyNatLt (a.comp p) (polyConst (bitEncode m)))
    (polyAllF hslot (polyPack (a.comp b) (f.comp a)) (polyConst (bitEncode (List.range m)))))
    (polyAllF hp (polyPack a (f.comp f)) (f.comp a))

private theorem polyRaw {N E C R : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E)
    (hC : IsPolyTime C) (hR : IsPolyTime R) :
    IsPolyTime fun z => raw m hs (N z) (E z) (C z) (R z) := by
  have gc := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hC).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have next := StreamScan.polyAppend (hR.comp polyAfterFrame)
    ((polyPack hN (polyConst [false])).comp StreamScan.polyDelimit)
  have key : IsPolyTime fun z => keyTest (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and gc (polyFrameCountEq hN hR))
    (polyAll2 key (polyConst []) hR next)) (polyAllF (polyRowTest m hs) (polyPack hE hR) hR)

private theorem polyVerify (m : ℕ) (hs : Edges) : IsPolyTime (verify m hs) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have pairs : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have graph : PolyDecodable PerfectHPackingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list pairs)
  have cert : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list pairs)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pairs))
  have h := combine Bool.and (combine Bool.and (graph _ x) (cert _ w))
    (polyRaw (m := m) (hs := hs) (x.comp polyFirstFrame) (x.comp polyAfterFrame)
      (w.comp polyFirstFrame) (w.comp polyAfterFrame))
  refine polyFromRaw h ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **PERFECT H-PACKING belongs to NP for every fixed `H` with a connected component of at least 3
vertices.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem perfectHPacking_mem_NP (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    perfectHPackingDec m hs ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.C (m + 1) * (Polynomial.X + 1)) ^ 2,
    verify m hs, polyVerify m hs, fun x => ?_⟩
  cases hx : bitDecode (α := PerfectHPackingInstance) x with
  | none => simp [perfectHPackingDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [perfectHPackingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, rs, hcheck, hsize⟩ := complete hH hx hw hf
      exact ⟨bitEncode (cs, rs), by simpa using hsize,
        (verify_eq hx (bitDecode_bitEncode (cs, rs))).trans hcheck⟩
    · rintro ⟨w, -, hw⟩
      cases h : bitDecode (α := Certificate) w with
      | none => simp [verify, h] at hw
      | some c =>
        obtain ⟨cs, rs⟩ := c
        rw [verify_eq hx h] at hw
        exact sound hH hw

end MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
