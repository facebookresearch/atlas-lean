/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to FEEDBACK VERTEX SET on perfect graphs

`satDec_polyManyOneRed_feedbackVertexSetPerfect` factors through VERTEX COVER.
For each edge, two new vertices each join both endpoints, forming a four-cycle.
The graph is bipartite, hence perfect. Deleting a cover leaves a union of stars.
Conversely, charge each deleted new vertex to the first endpoint of its edge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfect

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance whose graph is
perfect. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧
    MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect (Graph i)

open Classical in
/-- FEEDBACK VERTEX SET on perfect graphs as a decision problem over bitstrings. -/
noncomputable def feedbackVertexSetPerfectDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open SimpleGraph

private abbrev InputEdge := ℕ × ℕ

-- The two intermediate vertices for edge i have consecutive labels starting at n + 2i.
private def square (n : ℕ) (p : InputEdge × ℕ) : List InputEdge :=
  let w := n + p.2 + p.2
  [(p.1.1, w), (p.1.2, w), (p.1.1, w + 1), (p.1.2, w + 1)]

private def links (n : ℕ) (es : List InputEdge) := es.zipIdx.flatMap (square n)

private abbrev size (n : ℕ) (es : List InputEdge) := n + es.length + es.length

private def target (n : ℕ) (es : List InputEdge) (k : ℕ) : FeedbackVertexSetInstance :=
  (size n es, links n es, k)

private def OrderedEdges (n : ℕ) (es : List InputEdge) : Prop :=
  ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_square {e : InputEdge} {i u w : ℕ} :
    (u, w) ∈ square n (e, i) ↔
      (u = e.1 ∨ u = e.2) ∧ (w = n + i + i ∨ w = n + i + i + 1) := by
  simp only [square, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
  tauto

private theorem link_bounds (ho : OrderedEdges n es) {u w : ℕ} (h : (u, w) ∈ links n es) :
    u < n ∧ n ≤ w ∧ w < size n es := by
  obtain ⟨⟨e, i⟩, hi, hw⟩ := List.mem_flatMap.mp h
  have he : es[i]? = some e := List.mem_zipIdx_iff_getElem?.mp hi
  have := ho e (List.mem_iff_getElem?.mpr ⟨i, he⟩)
  have hi_lt : i < es.length := (List.getElem?_eq_some_iff.mp he).choose
  rw [mem_square] at hw
  unfold size
  omega

private theorem distinct_links (ho : OrderedEdges n es) : (links n es).Nodup := by
  have hd : (es.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  refine List.nodup_flatMap.mpr ⟨?_, (List.pairwise_map.mp hd).imp ?_⟩
  · rintro ⟨e, i⟩ hi
    have he : es[i]? = some e := List.mem_zipIdx_iff_getElem?.mp hi
    have hne := (ho e (List.mem_iff_getElem?.mpr ⟨i, he⟩)).1.ne
    simp [square, hne, Ne.symm hne]
  · rintro ⟨e, i⟩ ⟨f, j⟩ (hne : i ≠ j)
    apply List.disjoint_left.mpr
    rintro ⟨u, w⟩ he hf
    rw [mem_square] at he hf
    omega

-- On a nonempty edgeless induced graph both numbers are one. An edge witnesses
-- a clique of size two, and restricting the two-coloring supplies the opposite bound.
private theorem perfect_of_coloring {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : V → Fin 2) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect G := by
  classical
  intro s
  let H := G.induce s
  apply le_antisymm _ H.cliqueNum_le_chromaticNumber
  by_cases h : ∃ u v, H.Adj u v
  · obtain ⟨u, v, huv⟩ := h
    have col : H.Colorable 2 := ⟨Coloring.mk (fun x => c x.val) (fun h => hc _ _ h)⟩
    have cl : H.IsClique (↑({u, v} : Finset s) : Set s) := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        (isClique_pair.mpr fun _ => huv)
    have hcard := cl.card_le_cliqueNum
    rw [Finset.card_pair huv.ne] at hcard
    exact col.chromaticNumber_le.trans (Nat.cast_le.mpr hcard)
  · have hb : H = ⊥ := by
      ext u v
      exact ⟨fun a => (h ⟨u, v, a⟩).elim, False.elim⟩
    change H.chromaticNumber ≤ ↑H.cliqueNum
    rw [hb]
    cases isEmpty_or_nonempty s with
    | inl hs =>
      have col : (⊥ : SimpleGraph s).Colorable 0 :=
        ⟨Coloring.mk (fun x => isEmptyElim x) (fun h => False.elim h)⟩
      exact col.chromaticNumber_le.trans (Nat.cast_le.mpr (Nat.zero_le _))
    | inr hs => simp [chromaticNumber_bot, cliqueNum_bot]

private theorem target_valid (ho : OrderedEdges n es) (k : ℕ) : WellFormed (target n es k) := by
  refine ⟨⟨distinct_links ho, ?_⟩, ?_⟩
  · rintro ⟨u, w⟩ h
    obtain ⟨hu, hw, hb⟩ := link_bounds ho h
    exact ⟨(hu.trans_le hw).trans hb, hb, (hu.trans_le hw).ne,
      fun hr => (link_bounds ho hr).1.not_ge hw⟩
  · apply perfect_of_coloring (fun x => if x.val < n then 0 else 1)
    intro u v h
    rcases h.2 with huv | hvu
    · obtain ⟨hu, hv, _⟩ := link_bounds ho huv
      rw [ite_eq_left hu, ite_eq_right (Nat.not_lt.mpr hv)]
      decide
    · obtain ⟨hv, hu, _⟩ := link_bounds ho hvu
      rw [ite_eq_left hv, ite_eq_right (Nat.not_lt.mpr hu)]
      decide

-- In a forest the two paths of length two between distinct vertices must coincide.
private theorem same_middle {V : Type} {G : SimpleGraph V} (h : G.IsAcyclic)
    {u v a b : V} (hne : u ≠ v) (ha : G.Adj u a) (ha' : G.Adj v a)
    (hb : G.Adj u b) (hb' : G.Adj v b) : a = b := by
  let path (x : V) (p : G.Adj u x) (q : G.Adj v x) : G.Path u v :=
    ⟨.cons p (.cons q.symm .nil), Walk.IsPath.mk' (by
      change [u, x, v].Nodup
      simp [hne, p.ne, q.symm.ne])⟩
  have he := (isAcyclic_iff_subsingleton_path.mp h u v).elim (path a ha ha') (path b hb hb')
  simpa [path] using congrArg (fun p : G.Path u v => p.val.snd) he

private theorem acyclic_of_leaves {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (touch : ∀ x y, G.Adj x y → P x ∨ P y)
    (leaf : ∀ x, P x → ∀ y z, G.Adj x y → G.Adj x z → y = z) : G.IsAcyclic := by
  classical
  intro x p hp
  have h : ∃ y ∈ p.support, P y := by
    rcases touch _ _ (p.adj_snd hp.not_nil) with hx | hy
    · exact ⟨x, p.start_mem_support, hx⟩
    · exact ⟨p.snd, p.getVert_mem_support _, hy⟩
  obtain ⟨y, hy, hP⟩ := h
  let q := p.rotate y hy
  have hq : q.IsCycle := hp.rotate hy
  exact hq.snd_ne_penultimate (leaf y hP _ _ (q.adj_snd hq.not_nil)
    (q.adj_penultimate hq.not_nil).symm)

private def Hits (es : List InputEdge) (s : Finset ℕ) : Prop :=
  ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s

-- Restrict a set of labels to the vertex type of either graph.
private def vertices (m : ℕ) (s : Finset ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => x.val ∈ s

private theorem mem_vertices {m : ℕ} {x : Fin m} {s : Finset ℕ} :
    x ∈ vertices m s ↔ x.val ∈ s := by
  simp [vertices]

private theorem vertices_card (m : ℕ) (s : Finset ℕ) : (vertices m s).card ≤ s.card :=
  Finset.card_le_card_of_injOn Fin.val (fun _ hx => mem_vertices.mp hx)
    Fin.val_injective.injOn

-- Both links ending at the same new vertex come from the same indexed edge.
private theorem unique_neighbor {s : Finset ℕ} (hs : Hits es s) {u v w : ℕ}
    (hu : u ∉ s) (hv : v ∉ s) (h : (u, w) ∈ links n es) (g : (v, w) ∈ links n es) :
    u = v := by
  obtain ⟨⟨e, i⟩, hi, he⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨f, j⟩, hj, hf⟩ := List.mem_flatMap.mp g
  rw [mem_square] at he hf
  have hij : i = j := by omega
  subst j
  have h₁ : es[i]? = some e := List.mem_zipIdx_iff_getElem?.mp hi
  have h₂ : es[i]? = some f := List.mem_zipIdx_iff_getElem?.mp hj
  obtain rfl := Option.some.inj (h₁.symm.trans h₂)
  have hc := hs e (List.mem_iff_getElem?.mpr ⟨i, h₁⟩)
  rcases he.1 with rfl | rfl <;> rcases hf.1 with rfl | rfl <;> tauto

private theorem of_hits (ho : OrderedEdges n es) {s : Finset ℕ} (hk : s.card ≤ k)
    (hs : Hits es s) : FeedbackVertexSetFeasible (target n es k) := by
  let D := vertices (size n es) s
  refine ⟨D, (vertices_card _ s).trans hk, ?_⟩
  apply acyclic_of_leaves (fun x => n ≤ x.val.val)
  · intro x y h
    rcases h.2 with h | h
    · exact Or.inr (link_bounds ho h).2.1
    · exact Or.inl (link_bounds ho h).2.1
  · intro x hx y z hy hz
    have left {j : Fin (size n es)} (hj : j ∈ (↑Dᶜ : Set (Fin (size n es)))) :
        j.val ∉ s := fun hj' => Finset.mem_compl.mp hj (mem_vertices.mpr hj')
    apply Subtype.ext
    apply Fin.ext
    refine unique_neighbor (n := n) (w := x.val.val) hs (left y.property) (left z.property) ?_ ?_
    · exact hy.2.resolve_left fun h => (link_bounds ho h).1.not_ge hx
    · exact hz.2.resolve_left fun h => (link_bounds ho h).1.not_ge hx

-- A deleted old vertex pays for itself. A deleted new vertex pays for the lower endpoint.
private def charge (n : ℕ) (es : List InputEdge) (x : ℕ) : ℕ :=
  if x < n then x else (es[(x - n) / 2]?.getD (0, 0)).1

private theorem square_hit (ho : OrderedEdges n es)
    (D : Finset (Fin (size n es)))
    (h : ((Graph (target n es k)).induce (↑Dᶜ : Set (Fin (size n es)))).IsAcyclic) :
    Hits es (D.image fun x => charge n es x.val) := by
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hil : i < es.length := (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨huv, hv⟩ := ho e he
  have hu := huv.trans hv
  let w := n + i + i
  have hw : w + 1 < size n es := by unfold w size; omega
  have hw₀ : n ≤ w := by unfold w; omega
  have pay (t : ℕ) (ht : t = w ∨ t = w + 1) : charge n es t = e.1 := by
    have hidx : (t - n) / 2 = i := by unfold w at ht; omega
    rw [charge, ite_eq_right (by omega), hidx, hi]
    rfl
  by_contra! hmiss
  let R := (↑Dᶜ : Set (Fin (size n es)))
  have keep (j : ℕ) (hj : j < size n es) (hp : charge n es j = e.1 ∨ charge n es j = e.2) :
      (⟨j, hj⟩ : Fin (size n es)) ∈ R := by
    apply Finset.mem_compl.mpr
    intro hd
    have hin := Finset.mem_image_of_mem (fun x : Fin (size n es) => charge n es x.val) hd
    change charge n es j ∈ _ at hin
    rcases hp with hp | hp
    · exact hmiss.1 (hp ▸ hin)
    · exact hmiss.2 (hp ▸ hin)
  let u : R := ⟨⟨e.1, by omega⟩, keep _ _ (Or.inl (ite_eq_left hu))⟩
  let v : R := ⟨⟨e.2, by omega⟩, keep _ _ (Or.inr (ite_eq_left hv))⟩
  let a : R := ⟨⟨w, by omega⟩, keep _ _ (Or.inl (pay _ (.inl rfl)))⟩
  let b : R := ⟨⟨w + 1, hw⟩, keep _ _ (Or.inl (pay _ (.inr rfl)))⟩
  have indexed : (e, i) ∈ es.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
  have link (x y : R) (hx : x.val.val = e.1 ∨ x.val.val = e.2)
      (hy : y.val.val = w ∨ y.val.val = w + 1) :
      ((Graph (target n es k)).induce R).Adj x y := by
    have hlt : x.val.val < y.val.val := by omega
    exact ⟨fun hxy => hlt.ne (congrArg Fin.val hxy),
      Or.inl (List.mem_flatMap.mpr ⟨(e, i), indexed, mem_square.mpr ⟨hx, hy⟩⟩)⟩
  have ne : u ≠ v := fun eq => huv.ne (congrArg (fun x : R => x.val.val) eq)
  have eq := same_middle h ne (link u a (.inl rfl) (.inl rfl))
    (link v a (.inr rfl) (.inl rfl)) (link u b (.inl rfl) (.inr rfl))
    (link v b (.inr rfl) (.inr rfl))
  exact (Nat.ne_of_lt (Nat.lt_succ_self w)) (congrArg (fun x : R => x.val.val) eq)

private theorem feasible_iff (ho : OrderedEdges n es) :
    FeedbackVertexSetFeasible (target n es k) ↔ ∃ s : Finset ℕ, s.card ≤ k ∧ Hits es s := by
  constructor
  · rintro ⟨D, hd, ha⟩
    exact ⟨_, Finset.card_image_le.trans hd, square_hit (k := k) ho D ha⟩
  · rintro ⟨s, hk, hs⟩
    exact of_hits ho hk hs

-- The source problem asks for exactly k vertices. Enlarge the recovered cover if necessary.
private theorem cover_iff_feasible {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) :
    (∃ t : Finset (Fin n), t.card = k ∧ (toGraph n bits).IsVertexCover (t : Set (Fin n))) ↔
      FeedbackVertexSetFeasible (target n (edgesOfBits n bits) k) := by
  rw [feasible_iff (fun _ he => edge_increasing he)]
  constructor
  · rintro ⟨t, ht, hc⟩
    refine ⟨t.image Fin.val, Finset.card_image_le.trans ht.le, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨huv, hv⟩ := edge_increasing he
    let x : Fin n := ⟨u, huv.trans hv⟩
    let y : Fin n := ⟨v, hv⟩
    have ha : (toGraph n bits).Adj x y :=
      ⟨fun h => huv.ne (congrArg Fin.val h), (mem_edges hb huv hv).mp he⟩
    rcases hc ha with hx | hy
    · exact Or.inl (Finset.mem_image_of_mem Fin.val (show x ∈ t from hx))
    · exact Or.inr (Finset.mem_image_of_mem Fin.val (show y ∈ t from hy))
  · rintro ⟨s, hcard, hs⟩
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq ((vertices_card n s).trans hcard)
      (by simpa using hk)
    refine ⟨t, ht, ?_⟩
    have ordered (u v : Fin n) (huv : u < v) (ha : (toGraph n bits).Adj u v) :
        u ∈ t ∨ v ∈ t := by
      have he := (mem_edges hb huv v.isLt).mpr ha.2
      exact (hs _ he).imp (fun hu => hst (mem_vertices.mpr hu))
        (fun hv => hst (mem_vertices.mpr hv))
    intro u v ha
    rcases lt_or_gt_of_ne ha.ne with h | h
    · exact ordered u v h ha
    · exact (ordered v u h ha.symm).symm

-- The existing graph converter emits a fourth field which this reduction can ignore.
private abbrev Fields := ℕ × List InputEdge × ℕ × ℕ

private def invalid : FeedbackVertexSetInstance := (0, [(0, 0)], 0)

private def transform (p : Fields) : FeedbackVertexSetInstance :=
  if decide (p.1 < p.2.2.1) then invalid else target p.1 p.2.1 p.2.2.1

private theorem poly_transform : PolyRaw transform := by
  have hn : PolyRaw (fun p : Fields => p.1) := PolyRaw.fst
  have he : PolyRaw (fun p : Fields => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw (fun p : Fields => p.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hlen := he.comp PolyRaw.length
  have hs := (hn.natAdd hlen).natAdd hlen
  have hl : PolyRaw (fun p : Fields => links p.1 p.2.1) := by
    refine PolyRaw.listFlatMapIdx (f := fun p : Fields => square p.1) he ?_
    have hi : PolyRaw (fun q : Fields × InputEdge × ℕ => q.2.2) :=
      PolyRaw.snd.comp PolyRaw.snd
    have hx : PolyRaw (fun q : Fields × InputEdge × ℕ => q.2.1) :=
      PolyRaw.snd.comp PolyRaw.fst
    have hu := hx.comp PolyRaw.fst
    have hv := hx.comp PolyRaw.snd
    have hw := ((PolyRaw.fst.comp hn).natAdd hi).natAdd hi
    have hw' := hw.comp PolyRaw.succ
    exact (hu.pair hw).cons ((hv.pair hw).cons ((hu.pair hw').cons ((hv.pair hw').singleton)))
  exact ((hn.pair hk).comp PolyRaw.natLt).ite (PolyRaw.const invalid) (hs.pair (hl.pair hk))

private theorem invalid_rejected : feedbackVertexSetPerfectDec (bitEncode invalid) = false := by
  simp only [feedbackVertexSetPerfectDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨_, he⟩, _⟩, _⟩
  exact (he (0, 0) (by simp [invalid])).2.2.1 rfl

private theorem transform_correct {bits : List Bool} (hb : bits.length = (pairs n).length)
    (k m : ℕ) :
    vertexCoverDec (encodeKG k n bits) =
      feedbackVertexSetPerfectDec (bitEncode (transform (n, edgesOfBits n bits, k, m))) := by
  apply Bool.eq_iff_iff.mpr
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  by_cases hk : n < k
  · simp only [transform, hk, decide_true, ite_true, invalid_rejected,
      Bool.false_eq_true, iff_false]
    rintro ⟨s, hs, _⟩
    have hle := Finset.card_le_univ s
    rw [Fintype.card_fin] at hle
    omega
  · have ho : OrderedEdges n (edgesOfBits n bits) := fun _ he => edge_increasing he
    simp only [transform, hk, decide_false, Bool.false_eq_true, ite_false,
      feedbackVertexSetPerfectDec, bitDecode_bitEncode, decide_eq_true_eq, target_valid ho,
      true_and]
    exact cover_iff_feasible hb (le_of_not_gt hk)

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte polyIsEmpty)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem from_cover :
    Cslib.Complexity.PolyManyOneRed vertexCoverDec feedbackVertexSetPerfectDec := by
  obtain ⟨F, hF, henc⟩ := poly_transform
  let out (y : List Bool) := if y.isEmpty then [] else F y
  have hout : IsPolyTime out := polyIte polyIsEmpty (polyConst []) hF
  have hempty : feedbackVertexSetPerfectDec (out []) = false := rfl
  have hgood (p : Fields) : out (bitEncode p) = bitEncode (transform p) := by
    have hp : (bitEncode p).isEmpty = false := by
      rw [PolyRaw.encode_prod]
      cases bitEncode p.1 <;> rfl
    simp only [out, hp, Bool.false_eq_true, ite_false, henc]
  refine ⟨_, isPolyTime_cliqueToDensest.comp hout, ?_⟩
  intro x
  change vertexCoverDec x = feedbackVertexSetPerfectDec (out (cliqueToDensest x))
  cases hx : decodeKG x with
  | none =>
    rw [cliqueToDensest, hx, vertexCoverDec, kgDec_of_decodeKG_eq_none hx]
    exact hempty.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    simp only [cliqueToDensest, hx]
    rw [decodeKG_eq_some_iff.mp hx]
    by_cases hb : bits.length = (pairs n).length
    · rw [ite_eq_left hb, hgood]
      exact transform_correct hb k _
    · rw [ite_eq_right hb, hempty, vertexCoverDec, Bool.eq_false_iff, ne_eq,
        kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **SAT reduces to FEEDBACK VERTEX SET on perfect graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Brandstädt, Brito, Klein,
Nogueira and Protti (2013). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetPerfect :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetPerfectDec
    := by
  exact satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans (indSetDec_polyManyOneRed_vertexCoverDec.trans
      from_cover))

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfect
