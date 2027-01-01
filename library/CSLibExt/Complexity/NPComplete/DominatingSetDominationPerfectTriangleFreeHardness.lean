/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to DOMINATING SET on domination perfect triangle-free graphs

The reduction uses a vertex-cover incidence graph with pendant paths.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree

open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Finset

/-! ### Bipartite graphs with degree at most two on one side -/

-- Among minimum dominating sets, minimize the number of vertices on the low-degree side.
private theorem independent_minimum {V : Type} [fin : Fintype V] (G : SimpleGraph V)
    (low : V → Prop) (cross : ∀ x y, G.Adj x y → (low x ↔ ¬low y))
    (two : ∀ x, low x → ∀ a b c, G.Adj a x → G.Adj b x → G.Adj c x →
      b ≠ a → c ≠ a → b = c) : G.dominationNumber = G.indepDominationNumber := by
  classical
  obtain ⟨T, ht, _, hd⟩ := G.exists_indepDominationNumber_eq_card
  refine le_antisymm ((G.dominationNumber_le_card hd).trans_eq ht) ?_
  let candidates := univ.filter fun D : Finset V =>
    D.card ≤ G.dominationNumber ∧ G.IsDominating D
  obtain ⟨D₀, h₀, d₀⟩ := G.exists_dominationNumber_eq_card
  obtain ⟨D, hD, best⟩ := candidates.exists_min_image (fun D => (D.filter low).card)
    ⟨D₀, mem_filter.mpr ⟨mem_univ _, h₀.le, d₀⟩⟩
  obtain ⟨size, dom⟩ := (mem_filter.mp hD).2
  -- An internal edge lets us exchange its low endpoint for its only other neighbor,
  -- or simply delete it when there is none.
  have noEdge (x a : V) (hx : x ∈ D) (ha : a ∈ D) (h : G.Adj a x) (hl : low x) : False := by
    obtain ⟨b, hb, other⟩ : ∃ b, G.Adj b x ∧ ∀ c, G.Adj c x → c ≠ a → c = b := by
      by_cases ex : ∃ b, G.Adj b x ∧ b ≠ a
      · obtain ⟨b, hb, ne⟩ := ex
        exact ⟨b, hb, fun c hc hn => two x hl a c b h hc hb hn ne⟩
      · exact ⟨a, h, fun c hc hn => (ex ⟨c, hc, hn⟩).elim⟩
    let S := insert b (D.erase x)
    have keep {v} (hv : v ∈ D) (ne : v ≠ x) : v ∈ S :=
      mem_insert_of_mem (mem_erase.mpr ⟨ne, hv⟩)
    have ds : G.IsDominating S := by
      intro v
      by_cases eq : v = x
      · subst v; exact .inr ⟨a, keep ha h.ne, h⟩
      rcases dom v with hv | ⟨u, hu, huv⟩
      · exact .inl (keep hv eq)
      by_cases ux : u = x
      · subst u
        by_cases va : v = a
        · subst v; exact .inl (keep ha h.ne)
        · exact .inl (by rw [other v huv.symm va]; exact mem_insert_self ..)
      · exact .inr ⟨u, keep hu ux, huv⟩
    have small : S.card ≤ G.dominationNumber :=
      (card_insert_le ..).trans ((card_erase_add_one hx).le.trans size)
    have bound := best S (mem_filter.mpr ⟨mem_univ _, small, ds⟩)
    have hnb := (cross x b hb.symm).mp hl
    rw [show S = insert b (D.erase x) from rfl, filter_insert, ite_eq_right hnb,
      filter_erase] at bound
    exact (card_erase_lt_of_mem (mem_filter.mpr ⟨hx, hl⟩)).not_ge bound
  apply le_trans _ size
  apply G.indepDominationNumber_le_card
  refine ⟨?_, dom⟩
  intro x hx y hy _ h
  by_cases hl : low x
  · exact noEdge x y hx hy h.symm hl
  · exact noEdge y x hy hx h ((cross y x h.symm).mpr hl)

/-! ### Incidences and private paths -/

private abbrev Edges := List (ℕ × ℕ)

-- Vertex r+i is adjacent to the two entries of f i.
private def forks (r m : ℕ) (f : ℕ → ℕ × ℕ) : Edges :=
  (List.range m).flatMap fun i => [((f i).1, r + i), ((f i).2, r + i)]

private theorem mem_forks {r m u v : ℕ} {f : ℕ → ℕ × ℕ} :
    (u, v) ∈ forks r m f ↔ ∃ i < m, v = r + i ∧ (u = (f i).1 ∨ u = (f i).2) := by
  simp [forks, ← or_and_right, and_comm]

private theorem nodup_forks (r m : ℕ) (f : ℕ → ℕ × ℕ)
    (h : ∀ i < m, (f i).1 ≠ (f i).2) : (forks r m f).Nodup := by
  rw [forks, List.nodup_flatMap]
  constructor
  · intro i hi
    simp [h i (List.mem_range.mp hi)]
  · apply List.nodup_range.pairwise_of_forall_ne
    intro i _ j _ ne
    apply List.disjoint_iff_ne.mpr
    simp [ne]

-- The first p vertices include padding. Each i < p has a private path i -- 2p+i -- p+i.
private def links (p : ℕ) (es : Edges) : Edges :=
  forks (2 * p) p (fun i => (i, p + i)) ++
    forks (3 * p) es.length (fun i => es.getD i (0, 0))

private def target (p k : ℕ) (es : Edges) : DominatingSetInstance :=
  (3 * p + es.length, links p es, p + k)

variable {p k u v : ℕ} {es : Edges}

private theorem mem_links : (u, v) ∈ links p es ↔
    (∃ i < p, v = 2 * p + i ∧ (u = i ∨ u = p + i)) ∨
    ∃ i, ∃ hi : i < es.length, v = 3 * p + i ∧ (u = es[i].1 ∨ u = es[i].2) := by
  rw [links, List.mem_append, mem_forks, mem_forks]
  refine or_congr Iff.rfl (exists_congr fun i => ?_)
  by_cases hi : i < es.length
  · rw [List.getD_eq_getElem _ _ hi]
    simp [hi]
  · simp [hi]

private theorem bounds (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < p) (h : (u, v) ∈ links p es) :
    u < 2 * p ∧ 2 * p ≤ v ∧ v < 3 * p + es.length := by
  rcases mem_links.mp h with ⟨i, hi, rfl, h⟩ | ⟨i, hi, rfl, h⟩
  · omega
  · have := he es[i] (List.getElem_mem hi)
    omega

private theorem wellFormed (hp : 0 < p) (hk : k ≤ p) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < p) :
    WellFormed (target p k es) := by
  let G := Graph (target p k es)
  let low := fun x : Fin (3 * p + es.length) => 2 * p ≤ x.val
  have cross (x y) (h : G.Adj x y) : low x ↔ ¬low y := by
    unfold low
    rcases h.2 with h | h <;> have := bounds he h <;> omega
  refine ⟨⟨?_, ?_⟩, Nat.add_pos_left hp _, show p + k ≤ 3 * p + es.length by omega, ?_, ?_⟩
  · change (links p es).Nodup
    rw [links, List.nodup_append]
    refine ⟨nodup_forks _ _ _ (by intro i hi; dsimp; omega), nodup_forks _ _ _ ?_, ?_⟩
    · intro i hi
      rw [List.getD_eq_getElem _ _ hi]
      exact (he es[i] (List.getElem_mem hi)).1.ne
    · rintro ⟨u, v⟩ h₁ _ h₂ rfl
      obtain ⟨i, hi, h, _⟩ := mem_forks.mp h₁
      obtain ⟨j, _, h', _⟩ := mem_forks.mp h₂
      omega
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv, hn⟩ := bounds he h
    exact ⟨by change u < 3 * p + es.length; omega, hn, (hu.trans_le hv).ne,
      fun hr => (bounds he hr).1.not_ge hv⟩
  · intro s hs
    obtain ⟨a, b, c, ab, ac, bc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    have := cross a b ab
    have := cross a c ac
    have := cross b c bc
    tauto
  · intro U
    apply independent_minimum _ (fun x => low x.val) (fun x y => cross x.val y.val)
    intro x hx a b c ha hb hc ba ca
    have incoming (y : (U : Set _)) (h : G.Adj y.val x.val) :
        (y.val.val, x.val.val) ∈ links p es :=
      h.2.resolve_right fun hr => (bounds he hr).1.not_ge hx
    have pair : ∃ i j, ∀ y : (U : Set _), G.Adj y.val x.val → y.val.val = i ∨ y.val.val = j := by
      by_cases h : x.val.val < 3 * p
      · refine ⟨x.val.val - 2 * p, p + (x.val.val - 2 * p), fun y hy => ?_⟩
        rcases mem_links.mp (incoming y hy) with ⟨i, hi, hv, hu⟩ | ⟨i, _, hv, _⟩ <;> omega
      · let e := es.getD (x.val.val - 3 * p) (0, 0)
        refine ⟨e.1, e.2, fun y hy => ?_⟩
        rcases mem_links.mp (incoming y hy) with ⟨i, hi, hv, _⟩ | ⟨i, hi, hv, hu⟩
        · omega
        · simpa only [e, hv, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi] using hu
    obtain ⟨i, j, ends⟩ := pair
    have := ends a ha
    have := ends b hb
    have := ends c hc
    simp only [Ne, Subtype.ext_iff, Fin.ext_iff] at ba ca ⊢
    omega

/-! ### Accounting for the pendant paths -/

-- Choose the middle of every private path, together with a cover of the source edges.
private theorem of_cover (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < p) (S : Finset ℕ) (hs : S.card ≤ k)
    (hit : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) : DominatingSetFeasible (target p k es) := by
  let C := (range p).image (fun i => 2 * p + i) ∪ S
  let D := univ.filter fun v : Fin (3 * p + es.length) => v.val ∈ C
  have middle (i : ℕ) (hi : i < p) : (⟨2 * p + i, by omega⟩ : Fin (3 * p + es.length)) ∈ D :=
    mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi))⟩
  refine ⟨D, ?_, ?_⟩
  · have hD : D.card ≤ C.card := card_le_card_of_injOn Fin.val
      (fun _ h => (mem_filter.mp h).2) Fin.val_injective.injOn
    exact hD.trans ((card_union_le ..).trans (Nat.add_le_add
      (card_image_le.trans_eq (card_range _)) hs))
  · intro v
    change Fin (3 * p + es.length) at v
    by_cases hv : v.val < 2 * p
    · let i := if v.val < p then v.val else v.val - p
      have hi : i < p := by unfold i; split <;> omega
      refine .inr ⟨_, middle i hi, ?_, .inr (mem_links.mpr (.inl ⟨i, hi, rfl, ?_⟩))⟩
      · intro eq
        have : 2 * p + i = v.val := congrArg Fin.val eq
        omega
      · unfold i; split <;> omega
    by_cases hv' : v.val < 3 * p
    · have eq : v = ⟨2 * p + (v.val - 2 * p), by omega⟩ := Fin.ext (by dsimp; omega)
      exact .inl (eq.symm ▸ middle _ (by omega))
    let i := v.val - 3 * p
    have hi : i < es.length := by unfold i; omega
    have hm := List.getElem_mem (l := es) hi
    obtain ⟨h₁, h₂⟩ := he _ hm
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ S, u = es[i].1 ∨ u = es[i].2 :=
      (hit _ hm).elim (fun h => ⟨_, h, .inl rfl⟩) (fun h => ⟨_, h, .inr rfl⟩)
    refine .inr ⟨⟨u, by change u < 3 * p + es.length; omega⟩,
      mem_filter.mpr ⟨mem_univ _, mem_union_right _ hu⟩, ?_,
      .inl (mem_links.mpr (.inr ⟨i, hi, by unfold i; omega, hu'⟩))⟩
    intro eq
    have : u = v.val := congrArg Fin.val eq
    omega

-- Project a chosen edge vertex to its first endpoint and a chosen middle to its leaf.
private theorem to_cover (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < p)
    (h : DominatingSetFeasible (target p k es)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  obtain ⟨D, size, dom⟩ := h
  change Finset (Fin (3 * p + es.length)) at D
  change D.card ≤ p + k at size
  let project (v : ℕ) := if v < 2 * p then v else if v < 3 * p then v - p
    else (es.getD (v - 3 * p) (0, 0)).1
  let A := D.image fun v => project v.val
  have chosen {v} (hv : v ∈ D) : project v.val ∈ A := mem_image_of_mem _ hv
  have leaf (i : ℕ) (hi : i < p) : p + i ∈ A := by
    let v : Fin (3 * p + es.length) := ⟨p + i, by omega⟩
    rcases dom v with hv | ⟨u, hu, adj⟩
    · simpa only [v, project, ite_eq_left (show p + i < 2 * p by omega)] using chosen hv
    have hm : (p + i, u.val) ∈ links p es := adj.2.resolve_left fun h =>
      (show p + i < 2 * p by omega).not_ge (bounds he h).2.1
    have eq : u.val = 2 * p + i := by
      rcases mem_links.mp hm with ⟨j, hj, hv, hu⟩ | ⟨j, hj, hv, hu⟩
      · omega
      · have := he es[j] (List.getElem_mem hj)
        omega
    have : project u.val = p + i := by unfold project; split_ifs <;> omega
    exact this ▸ chosen hu
  refine ⟨A.filter (· < p), ?_, ?_⟩
  · have reserve : (range p).card ≤ (A.filter (fun x => ¬x < p)).card := by
      apply card_le_card_of_injOn (p + ·)
      · exact fun i hi => mem_filter.mpr
          ⟨leaf i (mem_range.mp hi), Nat.not_lt.mpr (Nat.le_add_right p i)⟩
      · exact fun _ _ _ _ eq => Nat.add_left_cancel eq
    rw [card_range] at reserve
    have := card_filter_add_card_filter_not (s := A) (· < p)
    have : A.card ≤ D.card := card_image_le
    omega
  · intro e he'
    obtain ⟨h₁, h₂⟩ := he e he'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'
    let v : Fin (3 * p + es.length) := ⟨3 * p + i, by omega⟩
    rcases dom v with hv | ⟨u, hu, adj⟩
    · have eq : project v.val = es[i].1 := by
        simp only [project, v, ite_eq_right (show ¬3 * p + i < 2 * p by omega),
          ite_eq_right (show ¬3 * p + i < 3 * p by omega), Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ hi]
      exact .inl (mem_filter.mpr ⟨eq ▸ chosen hv, h₁.trans h₂⟩)
    have hm : (u.val, 3 * p + i) ∈ links p es := adj.2.resolve_right fun h =>
      (bounds he h).1.not_ge (by change 2 * p ≤ 3 * p + i; omega)
    rcases mem_links.mp hm with ⟨j, hj, hv, _⟩ | ⟨j, _, hv, hu'⟩
    · omega
    obtain rfl : j = i := by omega
    have hu₀ : u.val < p := by omega
    have mem : u.val ∈ A.filter (· < p) := mem_filter.mpr
      ⟨by simpa only [project, ite_eq_left (show u.val < 2 * p by omega)] using chosen hu, hu₀⟩
    rcases hu' with eq | eq
    · exact .inl (eq ▸ mem)
    · exact .inr (eq ▸ mem)

private theorem feasible_iff {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hn : n ≤ p) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover ↑s) ↔
      DominatingSetFeasible (target p k (edgesOfBits n bits)) := by
  have he : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < p := fun _ h =>
    ⟨(edge_increasing h).1, (edge_increasing h).2.trans_le hn⟩
  constructor
  · rintro ⟨s, hs, hc⟩
    apply of_cover he (s.map Fin.valEmbedding) (by simp [hs])
    rintro ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := edge_increasing h
    have hadj : (toGraph n bits).Adj ⟨u, hu.trans hv⟩ ⟨v, hv⟩ :=
      ⟨fun h => hu.ne (congrArg Fin.val h), (mem_edges hb hu hv).mp h⟩
    exact (hc hadj).imp (fun h => mem_map_of_mem Fin.valEmbedding h)
      (fun h => mem_map_of_mem Fin.valEmbedding h)
  · intro h
    obtain ⟨S, hs, hit⟩ := to_cover he h
    let s := univ.filter fun u : Fin n => u.val ∈ S
    have size : s.card ≤ k := (card_le_card_of_injOn Fin.val (t := S)
      (fun _ h => (mem_filter.mp h).2) Fin.val_injective.injOn).trans hs
    obtain ⟨t, sub, _, ht⟩ := exists_subsuperset_card_eq (subset_univ s) size (by simpa using hk)
    have key (a b : Fin n) (lt : a < b) (ab : (toGraph n bits).Adj a b) : a ∈ t ∨ b ∈ t := by
      have mem (v : Fin n) (hv : v.val ∈ S) := sub (mem_filter.mpr ⟨mem_univ v, hv⟩)
      exact (hit _ ((mem_edges hb lt b.isLt).mpr ab.2)).imp (mem a) (mem b)
    refine ⟨t, ht, fun {a b} ab => ?_⟩
    exact (lt_or_gt_of_ne ab.ne).elim (fun h => key a b h ab) (fun h => (key b a h ab.symm).symm)

/-! ### Polynomial-time conversion of VERTEX COVER instances -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyDecode polyEncode)

private abbrev Bits := List Bool

private def emit (a b z : Bits) := delimit (delimit a ++ z) ++ delimit (delimit b ++ z)

private theorem poly_emit {a b z : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hz : IsPolyTime z) : IsPolyTime fun s => emit (a s) (b s) (z s) :=
  polyPack (polyPack ha hz) ((polyPack hb hz).comp polyDelimit)

-- Use the input length for p, so even the empty source graph gets a positive budget.
private def writeLinks (x es : Bits) :=
  (List.range x.length).flatMap (fun i =>
    emit (encodeNat i) (encodeNat (x.length + i)) (encodeNat (2 * x.length + i))) ++
  (List.range (frameMarks es).length).flatMap fun i =>
    let e := frameAt (encodeNat i) es
    emit (firstFrame e) (afterFrame e) (encodeNat (3 * x.length + i))

private def convert (x : Bits) : Bits :=
  let y := cliqueToDensest x
  let es := firstFrame (afterFrame y)
  let k := decodeNat (firstFrame (afterFrame (afterFrame y)))
  if y.isEmpty then [] else if decide (decodeNat (firstFrame y) < k) then [] else
    delimit (encodeNat (3 * x.length + (frameMarks es).length)) ++
      (delimit (writeLinks x es) ++ encodeNat (x.length + k))

/-- The framed incidence output follows `ConnectedDominatingSetHardness`; the two loops use
`PolynomialEncoding.FlatMapRange` with input length and number of edge frames as bounds. -/
private theorem poly_convert : IsPolyTime convert := by
  have lengthCode : IsPolyTime (fun s : Bits => encodeNat s.length) := by
    have strip (b : Bits) : firstFrame (delimit b) = b := by simpa using firstFrame_delimit b []
    simpa only [Function.comp_def, strip] using CardinalitySubsetSum.polyFramedLength.comp
      polyFirstFrame
  have unary : IsPolyTime (fun s : Bits => List.replicate s.length false) := by
    simpa using polySize Polynomial.X
  have hy := isPolyTime_cliqueToDensest
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hcount := he.comp hm
  have triple (n : ℕ) : 3 * n = n + n + n := by omega
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have ht := polyAppend (polyAppend hid hid) hid
  have hn : IsPolyTime fun x => encodeNat (3 * x.length +
      (frameMarks (firstFrame (afterFrame (cliqueToDensest x)))).length) := by
    simpa only [Function.comp_def, triple, List.length_append] using
      (polyAppend ht hcount).comp lengthCode
  have hbudget := polyEncodeAdd lengthCode hk
  simp only [decode_encodeNat] at hbudget
  refine polyIte (hy.comp polyIsEmpty) (polyConst []) (polyIte
    (polyNatLt (hy.comp polyFirstFrame) hk) (polyConst []) (polyPack hn (polyPack ?_ hbudget)))
  unfold writeLinks
  apply polyAppend
  · apply polyFlatMapRange unary
    apply poly_emit (polyFirstFrame.comp lengthCode)
    · simpa only [Function.comp_def, List.length_append] using
        (polyAppend polyAfterFrame polyFirstFrame).comp lengthCode
    · simpa only [Function.comp_def, List.length_append, two_mul] using
        (polyAppend (polyAppend polyAfterFrame polyAfterFrame) polyFirstFrame).comp lengthCode
  · apply polyFlatMapRange (hcount.comp unary)
    have edge := polyFrameAt (polyFirstFrame.comp lengthCode) (polyAfterFrame.comp he)
    apply poly_emit (edge.comp polyFirstFrame) (edge.comp polyAfterFrame)
    simpa only [Function.comp_def, List.length_append, triple] using
      (polyAppend (polyAfterFrame.comp ht) polyFirstFrame).comp lengthCode

private theorem writeLinks_eq (x : Bits) (es : Edges) :
    (frameMarks (bitEncode es)).length = es.length ∧
    writeLinks x (bitEncode es) = bitEncode (links x.length es) := by
  have count : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  refine ⟨count, ?_⟩
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap (links ..)]
  simp only [writeLinks, count, links, forks, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine congrArg₂ (· ++ ·) rfl (List.flatMap_congr fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  have atEdge : frameAt (encodeNat i) (bitEncode es) =
      delimit (encodeNat es[i].1) ++ encodeNat es[i].2 := by
    change frameAt _ ((es.map bitEncode).map delimit).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
    rfl
  rw [atEdge, firstFrame_delimit, afterFrame_delimit, List.getD_eq_getElem _ _ hi']
  rfl

private theorem correct (x : Bits) :
    vertexCoverDec x = dominatingSetDominationPerfectTriangleFreeDec (convert x) := by
  have bad (h : cliqueToDensest x = []) :
      dominatingSetDominationPerfectTriangleFreeDec (convert x) = false := by
    rw [show convert x = [] by simp [convert, h]]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [bad (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · let x := encodeKG k n bits
      let es := edgesOfBits n bits
      have hy : cliqueToDensest x = delimit (encodeNat n) ++
          (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
        simp only [x, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
        rfl
      have valid : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [hy]
        cases encodeNat n <;> rfl
      rw [and_iff_right hb]
      simp only [convert, valid, Bool.false_eq_true, ↓reduceIte]
      rw [hy]
      simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decide_eq_true_eq]
      by_cases hk : n < k
      · rw [ite_eq_left hk]
        refine iff_of_false ?_ (by exact Bool.false_ne_true)
        rintro ⟨s, hs, _⟩
        exact hk.not_ge (by simpa [hs] using card_le_univ s)
      obtain ⟨count, written⟩ := writeLinks_eq x es
      rw [ite_eq_right hk, written, count]
      change _ ↔ dominatingSetDominationPerfectTriangleFreeDec
        (bitEncode (target x.length k es)) = true
      rw [dominatingSetDominationPerfectTriangleFreeDec, bitDecode_bitEncode]
      simp only [decide_eq_true_eq]
      have hn : n < x.length := by simp [x, encodeKG]; omega
      have wf : WellFormed (target x.length k es) := wellFormed (by omega) (by omega)
        (fun _ h => ⟨(edge_increasing h).1, (edge_increasing h).2.trans hn⟩)
      rw [and_iff_right wf]
      exact feasible_iff hb hn.le (not_lt.mp hk)
    · rw [bad (by simp [cliqueToDensest, hb])]
      simp [hb]

/-- **SAT reduces to DOMINATING SET on domination perfect triangle-free graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI, class gc_553 (domination perfect ∩ triangle-free),
Domination is NP-complete (ISGCI class references: Zverovich and Zverovich (1991; 1995)). -/
public theorem satDec_polyManyOneRed_dominatingSetDominationPerfectTriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetDominationPerfectTriangleFreeDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨convert, poly_convert, correct⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree
