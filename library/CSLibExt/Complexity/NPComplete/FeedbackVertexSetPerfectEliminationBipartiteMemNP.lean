/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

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

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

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
  have hb : ∀ r ∈ rs, (bitEncode r).length ≤ 7 * x.length + 2 := by
    intro r hm
    obtain ⟨i, rfl⟩ := (hr _).mp hm
    have h₁ := Nat.size_le.mpr ((i.isLt.trans_le hl).trans Nat.lt_two_pow_self)
    have h₂ := (Nat.size_le_size (es.get i).1.isLt.le).trans hn
    have h₃ := (Nat.size_le_size (es.get i).2.isLt.le).trans hn
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only [row]
    omega
  refine (length_bitEncode_list_le hb).trans ?_
  rw [show 2 * (7 * x.length + 2) + 1 = 14 * x.length + 5 by omega]
  exact Nat.mul_le_mul_right _ (by simpa [rs] using hl)

/-! ### Polynomial tests on decoded data -/

private theorem testEnds {A : Type} [BitstringEncoding A] {f : A → List Edge} {P : A → ℕ → Prop}
    (h : Reads f) (k : Checks (fun z : A × ℕ => P z.1 z.2)) :
    Checks (fun a => bothEnds (f a) (P a)) := by
  have proj {g : A × Edge → ℕ} (hg : Reads g) : Checks (fun z : A × Edge => P z.1 (g z)) := by
    obtain ⟨u, hu, eu⟩ := Reads.self.fst.pair hg
    obtain ⟨v, hv, ev⟩ := k
    exact ⟨_, hu.comp hv, fun hx => ev (eu hx)⟩
  exact Checks.all (p := fun a e => P a e.1 ∧ P a e.2) h
    ((proj Reads.self.snd.fst).and (proj Reads.self.snd.snd))

private abbrev Cert := Bits × List Row

private theorem testValid : Checks (fun z : FeedbackVertexSetInstance × Cert =>
    valid z.1.2.1 z.2.2) := by
  unfold valid gone hit link
  repeat' first
    | apply testEnds
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.eq
    | apply Checks.lt
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd

open FeedbackVertexSetBipartite (feedbackVertexSetBipartite_mem_NP feedbackVertexSetBipartiteDec)

/-- **FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetPerfectEliminationBipartite_mem_NP :
    feedbackVertexSetPerfectEliminationBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hv, hV⟩ := feedbackVertexSetBipartite_mem_NP
  -- Run the bipartite verifier on the canonical instance, so that its answer and its
  -- witness budget depend only on the decoded input, not on the choice of raw bits.
  obtain ⟨c, hc, ec⟩ := Decodable.canon (α := FeedbackVertexSetInstance)
  -- Encoding the unary budget costs three bits per witness bit. Bound that encoding
  -- directly in terms of the encoded raw input, whose length is three times the raw length.
  obtain ⟨q, hq⟩ := polyLengthBound (hc.comp (polyReplicate p))
  have i := (Reads.self (α := FeedbackVertexSetInstance × Cert)).fst
  have w := (Reads.self (α := FeedbackVertexSetInstance × Cert)).snd.fst
  obtain ⟨f, hf, ef⟩ := i
  have budget : Reads (fun z : FeedbackVertexSetInstance × Cert =>
      p.eval (bitEncode z.1).length) := by
    refine ⟨_, ((hf.comp hc).comp (polyReplicate p)).comp polyLengthBinary, fun h => ?_⟩
    simp only [Function.comp_apply, ec _ _ (ef h), List.length_replicate]
    exact bitDecode_bitEncode _
  have base : Checks (fun z : FeedbackVertexSetInstance × Cert =>
      V (bitEncode z.1, z.2.1) = true) := by
    obtain ⟨g, hg, eg⟩ := w
    have hw := hg.comp (polyDecodeThen polyId [])
    refine ⟨_, (polyProd (hf.comp hc) hw).comp hv, fun h => ?_⟩
    simp only [Function.comp_apply, ec _ _ (ef h), eg h, Option.elim_some]
  have a := polyDecodable_nat
  have e := polyDecodable_prod a a
  have hi : PolyDecodable FeedbackVertexSetInstance :=
    polyDecodable_prod a (polyDecodable_prod (polyDecodable_list e) a)
  have hw : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_list (polyDecodable_prod a e))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ FeedbackVertexSet.FeedbackVertexSetFeasible i)
    (check := fun i t => t.1.length ≤ p.eval (bitEncode i).length ∧
      V (bitEncode i, t.1) = true ∧ valid i.2.1 t.2) hi hw
    (2 * q.comp (3 * Polynomial.X) + 1 + 2 * Polynomial.X * (14 * Polynomial.X + 5))
    (fun x => ?_) ((Checks.lengthLe w budget).and (base.and testValid))
    (fun i t ht => ?_) (fun x i hx hg => ?_)
  · cases h : bitDecode (α := FeedbackVertexSetInstance) x <;>
      simp [feedbackVertexSetPerfectEliminationBipartiteDec, h]
  · obtain ⟨n, E, K⟩ := i
    have h := (hV (bitEncode (n, E, K))).mpr ⟨t.1, ht.1, ht.2.1⟩
    simp only [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq] at h
    exact ⟨⟨h.1, h.1.2, sound h.1.1 ht.2.2⟩, h.2⟩
  · obtain ⟨n, E, K⟩ := i
    obtain ⟨⟨hwf, _, es, ho⟩, hfeas⟩ := hg
    obtain ⟨b, hl, ha⟩ := (hV (bitEncode (n, E, K))).mp (by
      simpa only [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
        using And.intro hwf hfeas)
    obtain ⟨rs, hr, hb⟩ := complete hx hwf.1 ho
    refine ⟨(b, rs), ⟨hl, ha, hr⟩, ?_⟩
    specialize hq x
    simp only [Function.comp_apply, ec _ _ hx, length_bitEncode_bits, List.length_replicate] at hq
    rw [length_bitEncode_prod, length_bitEncode_bits]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    omega

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
