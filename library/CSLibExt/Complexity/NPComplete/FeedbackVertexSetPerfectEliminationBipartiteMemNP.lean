/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# FEEDBACK VERTEX SET on perfect elimination bipartite graphs belongs to NP

A certificate is a certificate of FEEDBACK VERTEX SET on bipartite graphs followed by a list of
rows `(k, u, v)`, each ranking the pair `u v` by `k`. The verifier runs the bipartite verifier
and accepts the rows when each row's pair is an input edge, in either orientation; no rank
belongs to two different pairs; neither end of a row is an end of a row of smaller rank; the
pair is bisimplicial among the ends of input edges that no row of smaller rank has removed; and
every input edge has an end on some row. Sorted by rank, the distinct rows of an accepted
certificate form a perfect edge elimination ordering.

Conversely, a perfect edge elimination ordering lists distinct pairs, each an input edge in one
of its two orientations, so it has at most twice as many entries as the input edge list; ranked
by position, its pairs give rows that the verifier accepts. Neighbourhood tests range over the
ends of input edges only, so the verifier runs in polynomial time although the vertex count is
given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance Graph)

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × Edge

private def link (E : List Edge) (a b : ℕ) : Prop :=
  ∃ e ∈ E, (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)

private def hit (e : Edge) (a : ℕ) : Prop := a = e.1 ∨ a = e.2

private def gone (R : List Row) (k a : ℕ) : Prop :=
  ∃ s ∈ R, s.1 < k ∧ hit s.2 a

private def bothEnds (E : List Edge) (P : ℕ → Prop) : Prop :=
  ∀ e ∈ E, P e.1 ∧ P e.2

private def valid (E : List Edge) (R : List Row) : Prop :=
  (∀ r ∈ R, link E r.2.1 r.2.2 ∧
    (∀ s ∈ R, s.1 = r.1 → s.2.1 = r.2.1 ∧ s.2.2 = r.2.2) ∧
    ¬gone R r.1 r.2.1 ∧ ¬gone R r.1 r.2.2 ∧
    bothEnds E fun x => bothEnds E fun y =>
      ¬gone R r.1 x → ¬gone R r.1 y → link E r.2.1 x → link E r.2.2 y → link E x y) ∧
  ∀ e ∈ E, ∃ r ∈ R, hit r.2 e.1 ∨ hit r.2 e.2

variable {n K : ℕ} {E : List (ℕ × ℕ)} {R : List (ℕ × ℕ × ℕ)}

private theorem linked (hw : FeedbackVertexSet.WellFormed (n, E, K)) {a b : ℕ}
    (h : link E a b) : a < n ∧ b < n ∧ a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E) := by
  obtain ⟨⟨u, v⟩, hm, h⟩ := h
  obtain ⟨hu, hv, hd, -⟩ := hw.2 _ hm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv, hd, .inl hm⟩
  · exact ⟨hv, hu, Ne.symm hd, .inr hm⟩

private theorem adj_iff (hw : FeedbackVertexSet.WellFormed (n, E, K)) (a b : Fin n) :
    (Graph (n, E, K)).Adj a b ↔ link E a b := by
  change (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)) ↔ _
  constructor
  · rintro ⟨-, h | h⟩
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  · intro h
    obtain ⟨-, -, hd, hm⟩ := linked hw h
    exact ⟨fun he => hd (congrArg Fin.val he), hm⟩

private theorem useEnds {P : ℕ → Prop} (h : bothEnds E P) {a b : ℕ} (hab : link E a b) :
    P b := by
  obtain ⟨e, he, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ := hab
  · exact (h e he).2
  · exact (h e he).1

private def row (es : List (Fin n × Fin n)) (rank : Fin es.length → ℕ)
    (j : Fin es.length) : Row := (rank j, (es.get j).1, (es.get j).2)

private theorem prefix_iff (es : List (Fin n × Fin n)) (a : Fin n) (k : ℕ) :
    a ∈ endpoints (es.take k) ↔
      ∃ j : Fin es.length, j.val < k ∧ (a = (es.get j).1 ∨ a = (es.get j).2) := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.length_take, lt_min_iff] at hj
    rw [List.getElem_take] at h
    exact ⟨⟨j, hj.2⟩, hj.1, h⟩
  · rintro ⟨j, hj, h⟩
    have hi : j.val < (es.take k).length := by simp [hj]
    exact ⟨_, List.getElem_mem hi, by rw [List.getElem_take]; exact h⟩

private theorem characterize (hw : FeedbackVertexSet.WellFormed (n, E, K))
    (es : List (Fin n × Fin n)) (rank : Fin es.length → ℕ) (hs : StrictMono rank)
    (hr : ∀ r, r ∈ R ↔ ∃ i, row es rank i = r) :
    valid E R ↔ IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es := by
  have someRow (P : Row → Prop) : (∃ r ∈ R, P r) ↔ ∃ i, P (row es rank i) := by
    constructor
    · rintro ⟨r, hm, hp⟩
      obtain ⟨i, rfl⟩ := (hr r).mp hm
      exact ⟨i, hp⟩
    · rintro ⟨i, hp⟩
      exact ⟨_, (hr _).mpr ⟨i, rfl⟩, hp⟩
  have rem (i : Fin es.length) (x : Fin n) :
      gone R (rank i) x ↔ x ∈ endpoints (es.take i.val) := by
    rw [prefix_iff]
    simp only [gone, someRow, row, hs.lt_iff_lt, hit,
      Fin.val_inj, Fin.lt_def]
  have last (x : Fin n) : (∃ r ∈ R, hit r.2 x) ↔ x ∈ endpoints es := by
    have ht := prefix_iff es x es.length
    rw [List.take_length] at ht
    rw [ht]
    simp only [someRow, row, hit, Fin.val_inj, Fin.isLt, true_and]
  constructor
  · rintro ⟨h, hc⟩
    constructor
    · intro j hj
      let i : Fin es.length := ⟨j, hj⟩
      obtain ⟨ha, -, hu, hv, hb⟩ := h _ ((hr _).2 ⟨i, rfl⟩)
      refine ⟨mt (rem i _).2 hu, mt (rem i _).2 hv, (adj_iff hw _ _).2 ha, ?_⟩
      intro x hx y hy hux hvy
      have h₁ := (adj_iff hw _ _).1 hux
      have h₂ := (adj_iff hw _ _).1 hvy
      exact (adj_iff hw _ _).2 (useEnds (useEnds hb h₁) h₂
        (mt (rem i x).1 hx) (mt (rem i y).1 hy) h₁ h₂)
    · intro x y hx hy hadj
      obtain ⟨e, he, heq⟩ := (adj_iff hw _ _).1 hadj
      obtain ⟨r, hr', hh⟩ := hc e he
      have h₁ := mt (last x).1 hx
      have h₂ := mt (last y).1 hy
      rcases heq with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hh <;> grind
  · rintro ⟨h, hc⟩
    constructor
    · intro r hm
      obtain ⟨i, rfl⟩ := (hr _).1 hm
      obtain ⟨hu, hv, ha, hb⟩ := h i i.isLt
      refine ⟨(adj_iff hw _ _).1 ha, ?_, mt (rem i _).1 hu, mt (rem i _).1 hv, ?_⟩
      · intro s hs'
        obtain ⟨j, rfl⟩ := (hr _).1 hs'
        intro he
        have := hs.injective (show rank j = rank i from he)
        subst j
        exact ⟨rfl, rfl⟩
      · have aux (x y : ℕ) (hx : ¬gone R (rank i) x) (hy : ¬gone R (rank i) y)
            (h₁ : link E (es.get i).1 x) (h₂ : link E (es.get i).2 y) : link E x y := by
          let u : Fin n := ⟨x, (linked hw h₁).2.1⟩
          let v : Fin n := ⟨y, (linked hw h₂).2.1⟩
          exact (adj_iff hw u v).1 (hb u (mt (rem i u).2 hx) v (mt (rem i v).2 hy)
            ((adj_iff hw _ u).2 h₁) ((adj_iff hw _ v).2 h₂))
        exact fun e _ => ⟨fun f _ => ⟨aux _ _, aux _ _⟩, fun f _ => ⟨aux _ _, aux _ _⟩⟩
    · intro e he
      obtain ⟨hu, hv, -⟩ := hw.2 _ he
      let x : Fin n := ⟨e.1, hu⟩
      let y : Fin n := ⟨e.2, hv⟩
      by_contra! hn
      exact hc x y (mt (last x).2 fun ⟨r, h', ha⟩ => (hn r h').1 ha)
        (mt (last y).2 fun ⟨r, h', ha⟩ => (hn r h').2 ha)
        ((adj_iff hw _ _).2 ⟨e, he, .inl ⟨rfl, rfl⟩⟩)

private theorem sound (hw : FeedbackVertexSet.WellFormed (n, E, K)) (h : valid E R) :
    ∃ es, IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es := by
  let cmp (a b : Row) := decide (a.1 ≤ b.1)
  let L := R.dedup.mergeSort cmp
  have perm : L.Perm R.dedup := List.mergeSort_perm _ _
  have mem (r : Row) : r ∈ L ↔ r ∈ R := perm.mem_iff.trans List.mem_dedup
  have ordered : L.Pairwise (fun r s => r.1 ≤ s.1) := by
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
      R.dedup
  have nd : L.Nodup := perm.nodup_iff.mpr (List.nodup_dedup _)
  have hm (i : Fin L.length) : L.get i ∈ R := (mem _).mp (List.get_mem _ _)
  have step (i : Fin L.length) := h.1 _ (hm i)
  have bounds (i : Fin L.length) := linked hw (step i).1
  let edge (i : Fin L.length) : Fin n × Fin n :=
    (⟨(L.get i).2.1, (bounds i).1⟩, ⟨(L.get i).2.2, (bounds i).2.1⟩)
  let es := List.ofFn edge
  have len : es.length = L.length := List.length_ofFn
  let idx (i : Fin es.length) := i.cast len
  let rank (i : Fin es.length) := (L.get (idx i)).1
  have eq (i : Fin es.length) : row es rank i = L.get (idx i) := by
    have he : es.get i = edge (idx i) := by simp [es, List.get_eq_getElem, idx, Fin.cast]
    rw [row, he]
  refine ⟨es, (characterize hw es rank ?_ ?_).mp h⟩
  · intro i j hij
    let a := idx i
    let b := idx j
    have hab : a.val < b.val := hij
    have le : rank i ≤ rank j :=
      List.pairwise_iff_getElem.mp ordered _ _ a.isLt b.isLt hab
    refine lt_of_le_of_ne le fun he => ?_
    have same := (step b).2.1 _ (hm a) he
    exact List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
      _ _ a.isLt b.isLt hab (Prod.ext he (Prod.ext same.1 same.2))
  · intro r
    simp only [eq]
    constructor
    · intro hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem r).mpr hr)
      exact ⟨⟨j, by rwa [len]⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact hm _

private theorem order_length {es : List (Fin n × Fin n)}
    (ho : IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es) :
    es.length ≤ 2 * E.length := by
  let f (e : Fin n × Fin n) : Edge := (e.1, e.2)
  have nd : (es.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have ht : i < (es.take j).length := by simp [hi, hij]
    apply (ho.1 j hj).1
    refine ⟨_, List.getElem_mem ht, .inl ?_⟩
    rw [List.getElem_take]
    exact Fin.ext (congrArg Prod.fst he.symm)
  have sub : es.map f ⊆ E ++ E.map Prod.swap := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have ha := (ho.1 j hj).2.2.1
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    rcases ha.2 with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
  simpa [two_mul] using nd.length_le_of_subset sub

private theorem rows_length (m : ℕ) (rs : List Row)
    (h : ∀ r ∈ rs, r.1.size ≤ 2 * m ∧ r.2.1.size ≤ m ∧ r.2.2.size ≤ m) :
    (bitEncode rs).length ≤ rs.length * (14 * m + 5) := by
  induction rs with
  | nil => simp only [List.length_nil, Nat.zero_mul]; rfl
  | cons r rs ih =>
    obtain ⟨ha, hb, hc⟩ := h r (by simp)
    have ht := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul]
    omega

private theorem complete {x : Bits} (hx : bitDecode x = some (n, E, K))
    (hw : FeedbackVertexSet.WellFormed (n, E, K)) {es : List (Fin n × Fin n)}
    (ho : IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es) :
    ∃ rs, valid E rs ∧ (bitEncode rs).length ≤ 2 * x.length * (14 * x.length + 5) := by
  let rs := List.ofFn (row es Fin.val)
  have hr (r : Row) : r ∈ rs ↔ ∃ i, row es Fin.val i = r := List.mem_ofFn
  refine ⟨rs, (characterize hw es Fin.val (fun _ _ h => h) hr).mpr ho, ?_⟩
  have hl := (order_length ho).trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
  have hn : n.size ≤ x.length := by
    obtain ⟨p, t, rfl, hp, -⟩ := decoded_pair_parts hx
    have hp' : decodeNat p = n := Option.some.inj hp
    have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hp',
      BinaryNatEncoding.length_encodeNat] at hb
    rw [List.length_append, length_delimit]
    omega
  refine le_trans (rows_length x.length rs ?_) (Nat.mul_le_mul_right _ ?_)
  · intro r hm
    obtain ⟨i, rfl⟩ := (hr _).mp hm
    exact ⟨Nat.size_le.mpr ((i.isLt.trans_le hl).trans Nat.lt_two_pow_self),
      (Nat.size_le_size (es.get i).1.isLt.le).trans hn,
      (Nat.size_le_size (es.get i).2.isLt.le).trans hn⟩
  · simpa [rs] using hl

/-! ### Polynomial tests on decoded data

A projection keeps the original bits of the field, including any noncanonical encoding.
A bounded quantifier extends the context with one more field for its body.
-/

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def tests (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem identityBits : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem selfRead : reads (fun a : A => a) :=
  ⟨_, identityBits, fun _ _ h => h⟩

private theorem leftRead {f : A → B × C} (h : reads f) : reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (he x a ha)).1⟩

private theorem rightRead {f : A → B × C} (h : reads f) : reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (he x a ha)).2⟩

private theorem decodePack {x y : Bits} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hx, hy, Option.map_some]

private theorem testEq {f g : A → ℕ} (hf : reads f) (hg : reads g) :
    tests (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun x a ha => ?_⟩
  have h₁ : decodeNat (u x) = f a := Option.some.inj (eu x a ha)
  have h₂ : decodeNat (v x) = g a := Option.some.inj (ev x a ha)
  simp only [decide_eq_true_eq, h₁, h₂]

private theorem testLt {f g : A → ℕ} (hf : reads f) (hg : reads g) :
    tests (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun x a ha => ?_⟩
  have h₁ : decodeNat (u x) = f a := Option.some.inj (eu x a ha)
  have h₂ : decodeNat (v x) = g a := Option.some.inj (ev x a ha)
  simp only [decide_eq_true_eq, h₁, h₂]

private theorem testNot {P : A → Prop} (h : tests P) : tests (fun a => ¬P a) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨_, polyNotB hg, fun x a ha => ?_⟩
  simp [← he x a ha]

private theorem testAnd {P Q : A → Prop} (h : tests P) (k : tests Q) :
    tests (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, combine Bool.and hu hv, fun x a ha => by
    rw [Bool.and_eq_true, eu x a ha, ev x a ha]⟩

private theorem testOr {P Q : A → Prop} (h : tests P) (k : tests Q) :
    tests (fun a => P a ∨ Q a) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, combine Bool.or hu hv, fun x a ha => by
    rw [Bool.or_eq_true, eu x a ha, ev x a ha]⟩

private theorem testImp {P Q : A → Prop} (h : tests P) (k : tests Q) :
    tests (fun a => P a → Q a) := by
  simpa only [Classical.not_not, or_iff_not_imp_left] using testOr (testNot h) k

private theorem testAll {f : A → List B} {P : A → B → Prop}
    (h : reads f) (k : tests (fun z : A × B => P z.1 z.2)) :
    tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  let body := fun x y => v (delimit x ++ y)
  have hb : IsPolyTime (fun s => body (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hv
  refine ⟨_, polyAllF (P := body) hb identityBits hu, fun x a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (eu x a ha)]
  · simp
  · intro y b hy
    exact Bool.eq_iff_iff.mpr ((ev _ _ (decodePack ha hy)).trans decide_eq_true_iff.symm)

private theorem testSome {f : A → List B} {P : A → B → Prop}
    (h : reads f) (k : tests (fun z : A × B => P z.1 z.2)) :
    tests (fun a => ∃ b ∈ f a, P a b) := by
  simpa only [not_forall, not_imp, not_not, exists_prop] using
    testNot (testAll (P := fun a b => ¬P a b) h (testNot k))

private theorem testEnds {f : A → List Edge} {P : A → ℕ → Prop}
    (h : reads f) (k : tests (fun z : A × ℕ => P z.1 z.2)) :
    tests (fun a => bothEnds (f a) (P a)) := by
  have proj (g : Edge → ℕ) (hg : reads g) :
      tests (fun z : A × Edge => P z.1 (g z.2)) := by
    obtain ⟨u, hu, eu⟩ := hg
    obtain ⟨v, hv, ev⟩ := k
    refine ⟨_, (polyPack polyFirstFrame (polyAfterFrame.comp hu)).comp hv, ?_⟩
    rintro x ⟨a, e⟩ hx
    obtain ⟨ha, he⟩ := decode_pair_fields hx
    exact ev _ _ (decodePack ha (eu _ _ he))
  exact testAll (P := fun a e => P a e.1 ∧ P a e.2) h
    (testAnd (proj Prod.fst (leftRead selfRead)) (proj Prod.snd (rightRead selfRead)))

private theorem testLink {f : A → List Edge} {u v : A → ℕ}
    (hf : reads f) (hu : reads u) (hv : reads v) :
    tests (fun a => link (f a) (u a) (v a)) := by
  have lift {D : Type} [BitstringEncoding D] {g : A → D} (h : reads g) :
      reads (fun z : A × Edge => g z.1) := by
    obtain ⟨w, hw, ew⟩ := h
    exact ⟨_, polyFirstFrame.comp hw, fun _ _ hx => ew _ _ (decode_pair_fields hx).1⟩
  have e := rightRead (selfRead (A := A × Edge))
  exact testSome (P := fun a e => (e.1 = u a ∧ e.2 = v a) ∨ (e.1 = v a ∧ e.2 = u a)) hf
    (testOr (testAnd (testEq (leftRead e) (lift hu)) (testEq (rightRead e) (lift hv)))
      (testAnd (testEq (leftRead e) (lift hv)) (testEq (rightRead e) (lift hu))))

private theorem testValid : tests (fun z : List Edge × List Row => valid z.1 z.2) := by
  unfold valid gone hit
  repeat' first
    | apply testEnds
    | apply testLink
    | apply testAnd
    | apply testOr
    | apply testAll
    | apply testSome
    | apply testNot
    | apply testImp
    | apply testEq
    | apply testLt
    | exact selfRead
    | apply leftRead
    | apply rightRead

private abbrev Verifier := Bits × Bits → Bool

private def verify (p : Polynomial ℕ) (V : Verifier) (g : Bits → Bool) (q : Bits × Bits) :
    Bool :=
  let w := firstFrame q.2
  let rs := afterFrame q.2
  V (q.1, w) && decide (w.length ≤ p.eval q.1.length) &&
    (bitDecode (α := List Row) rs).isSome &&
    g (delimit (firstFrame (afterFrame q.1)) ++ rs)

private theorem polyVerify (p : Polynomial ℕ) {V : Verifier} {g : Bits → Bool}
    (hv : IsPolyTime V) (hg : IsPolyTime g) : IsPolyTime (verify p V g) := by
  have un : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have cert := polyAfterFrame.comp un
  have w := cert.comp polyFirstFrame
  have rs := cert.comp polyAfterFrame
  have hV := (StreamScan.polyPair x w).comp hv
  have hlen := (StreamScan.polyPair (x.comp (polySize p)) w).comp polyLengthLe
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hr : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat pair)
  have ht := (polyPack ((x.comp polyAfterFrame).comp polyFirstFrame) rs).comp hg
  have h := combine Bool.and (combine Bool.and (combine Bool.and hV hlen) (hr _ rs)) ht
  refine polyFromRaw h fun ⟨a, b⟩ => ?_
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, List.length_replicate, verify]

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open FeedbackVertexSetBipartite (feedbackVertexSetBipartite_mem_NP feedbackVertexSetBipartiteDec)

/-- **FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetPerfectEliminationBipartite_mem_NP :
    feedbackVertexSetPerfectEliminationBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hv, hV⟩ := feedbackVertexSetBipartite_mem_NP
  obtain ⟨g, hg, hg'⟩ := testValid
  refine ⟨2 * p + 1 + 2 * Polynomial.X * (14 * Polynomial.X + 5), verify p V g,
    polyVerify p hv hg, fun x => ?_⟩
  specialize hV x
  cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
  | none =>
    simp only [feedbackVertexSetBipartiteDec, hx, Bool.false_eq_true] at hV
    simp only [feedbackVertexSetPerfectEliminationBipartiteDec, hx, Bool.false_eq_true]
    refine ⟨False.elim, ?_⟩
    rintro ⟨w, -, hw⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hV.mpr ⟨_, hw.1.1.2, hw.1.1.1⟩
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [feedbackVertexSetBipartiteDec, hx, decide_eq_true_eq] at hV
    simp only [feedbackVertexSetPerfectEliminationBipartiteDec, hx, decide_eq_true_eq]
    have he := (decode_pair_fields (decode_pair_fields hx).2).1
    constructor
    · rintro ⟨⟨hw, _, es, ho⟩, hf⟩
      obtain ⟨w, hl, ha⟩ := hV.mp ⟨hw, hf⟩
      obtain ⟨rs, hr, hb⟩ := complete hx hw.1 ho
      refine ⟨delimit w ++ bitEncode rs, ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
        omega
      · have ht := (hg' _ _ (decodePack he (bitDecode_bitEncode rs))).mpr hr
        simp only [verify, firstFrame_delimit, afterFrame_delimit, ha, hl, decide_true,
          bitDecode_bitEncode, Option.isSome_some, ht, Bool.and_self]
    · rintro ⟨w, -, ha⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ha
      obtain ⟨⟨⟨hv', hl⟩, rs, hr⟩, ht⟩ := ha
      obtain ⟨hw, hf⟩ := hV.mpr ⟨_, hl, hv'⟩
      exact ⟨⟨hw, hw.2, sound hw.1 ((hg' _ _ (decodePack he hr)).mp ht)⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
