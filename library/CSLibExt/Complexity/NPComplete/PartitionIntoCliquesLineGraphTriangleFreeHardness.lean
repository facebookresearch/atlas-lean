/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeDefs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolarDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma

/-!
# SAT reduces to PARTITION INTO CLIQUES on line graphs of triangle-free graphs

The reduction uses the line graph of a twice-subdivided VERTEX COVER instance.
The same reduction works for monopolar graphs: the middle edges are independent,
and the outer edges form one clique per original endpoint.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree

open PartitionIntoCliques PartitionIntoCliquesMonopolar BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

noncomputable section

/-! ### The three edges of each subdivided path -/

-- The two new vertices on path i are its ports. Each is attached to one old vertex.
private abbrev Port (m : ℕ) := Fin m × Bool
private abbrev Site (m : ℕ) := Fin m ⊕ Port m

variable {m n : ℕ}

-- A site is a middle edge or an outer edge. Contact includes equality.
private def Contact (f : Port m → Fin n) : Site m → Site m → Prop
  | .inl i, .inl j => i = j
  | .inl i, .inr p => i = p.1
  | .inr p, .inl i => p.1 = i
  | .inr p, .inr q => f p = f q

private def segment (f : Port m → Fin n) : Site m → Sym2 (Fin n ⊕ Port m)
  | .inl i => s(.inr (i, false), .inr (i, true))
  | .inr p => s(.inl (f p), .inr p)

private def root (f : Port m → Fin n) := SimpleGraph.fromEdgeSet (Set.range (segment f))

private theorem triangleFree (f : Port m → Fin n)
    (hne : ∀ i, f (i, false) ≠ f (i, true)) : (root f).CliqueFree 3 := by
  have inside (p q : Port m) (h : (root f).Adj (.inr p) (.inr q)) :
      p.1 = q.1 ∧ p.2 ≠ q.2 := by
    obtain ⟨⟨i | i, he⟩, -⟩ := SimpleGraph.fromEdgeSet_adj _ |>.mp h <;>
      simp only [segment, Sym2.eq_iff] at he <;> grind
  have outside (v : Fin n) (p : Port m) (h : (root f).Adj (.inl v) (.inr p)) :
      v = f p := by
    obtain ⟨⟨i | i, he⟩, -⟩ := SimpleGraph.fromEdgeSet_adj _ |>.mp h <;>
      simp only [segment, Sym2.eq_iff] at he <;> grind
  have old (v w : Fin n) (h : (root f).Adj (.inl v) (.inl w)) : False := by
    obtain ⟨⟨i | i, he⟩, -⟩ := SimpleGraph.fromEdgeSet_adj _ |>.mp h <;>
      simp [segment] at he
  have mixed (v : Fin n) (p q : Port m) (hp : (root f).Adj (.inl v) (.inr p))
      (hq : (root f).Adj (.inl v) (.inr q)) (h : (root f).Adj (.inr p) (.inr q)) : False := by
    obtain ⟨r, s⟩ := inside p q h
    have eq := (outside v p hp).symm.trans (outside v q hq)
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    change i = j at r
    subst j
    change a ≠ b at s
    cases a <;> cases b
    · exact s rfl
    · exact hne i eq
    · exact hne i eq.symm
    · exact s rfl
  intro S hS
  obtain ⟨a, b, c, ab, ac, bc, -⟩ := SimpleGraph.is3Clique_iff.mp hS
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact old _ _ ab
  · exact old _ _ ab
  · exact old _ _ ac
  · exact mixed _ _ _ ab ac bc
  · exact old _ _ bc
  · exact mixed _ _ _ ab.symm bc ac
  · exact mixed _ _ _ ac.symm bc.symm ab
  · have hab := (inside _ _ ab).2
    have hac := (inside _ _ ac).2
    have hbc := (inside _ _ bc).2
    exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ hab hac hbc

private def edgeEquiv (f : Port m → Fin n) : Site m ≃ (root f).edgeSet := by
  have mem (x : Site m) : segment f x ∈ (root f).edgeSet := by
    have hx : segment f x ∈ Set.range (segment f) := ⟨x, rfl⟩
    cases x <;> rw [segment, SimpleGraph.mem_edgeSet, root, SimpleGraph.fromEdgeSet_adj] <;>
      exact ⟨hx, by simp⟩
  refine Equiv.ofBijective (fun x => ⟨segment f x, mem x⟩) ⟨?_, ?_⟩
  · intro x y h
    have he : segment f x = segment f y := congrArg Subtype.val h
    cases x <;> cases y <;> simp only [segment, Sym2.eq_iff] at he <;> grind
  · rintro ⟨e, he⟩
    rw [root, SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨x, rfl⟩ := he.1
    exact ⟨x, rfl⟩

private theorem contact_iff (f : Port m → Fin n) (x y : Site m) :
    (∃ v, v ∈ segment f x ∧ v ∈ segment f y) ↔ Contact f x y := by
  rcases x with i | ⟨i, _ | _⟩ <;> rcases y with j | ⟨j, _ | _⟩ <;>
    simp only [segment, Sym2.mem_iff, Contact, or_and_right, exists_or, exists_eq_left] <;>
    grind

private theorem lineGraphOf {N : ℕ} {G : SimpleGraph (Fin N)} (e : Site m ≃ Fin N)
    (f : Port m → Fin n) (hne : ∀ i, f (i, false) ≠ f (i, true))
    (adj : ∀ x y, G.Adj (e x) (e y) ↔ x ≠ y ∧ Contact f x y) :
    IsLineGraphOfTriangleFree G := by
  let r := SimpleGraph.Iso.map (Fintype.equivFin _) (root f)
  refine ⟨_, _, (triangleFree f hne).comap ⟨r.symm.toCopy⟩, ⟨?_⟩⟩
  refine RelIso.trans (show G ≃g (root f).lineGraph from ?_) r.lineGraph
  refine ⟨e.symm.trans (edgeEquiv f), ?_⟩
  intro a b
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  rw [adj, SimpleGraph.lineGraph_adj_iff_exists]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact and_congr_right fun _ => contact_iff f x y

/-! ### Accounting for the middle edges -/

private theorem assign (f : Port m → Fin n) (s : Finset (Fin n))
    (hit : ∀ i, f (i, false) ∈ s ∨ f (i, true) ∈ s) :
    ∃ c : Site m → Fin (m + s.card), ∀ x y, c x = c y → Contact f x y := by
  let color : Site m → Fin m ⊕ ↥s := Sum.elim Sum.inl fun p =>
    if h : f p ∈ s then .inr ⟨f p, h⟩ else .inl p.1
  let e : (Fin m ⊕ ↥s) ≃ Fin (m + s.card) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨e ∘ color, fun x y h => ?_⟩
  have he := e.injective h
  rcases x with i | ⟨i, a⟩ <;> rcases y with j | ⟨j, b⟩ <;>
    simp only [color, Sum.elim_inl, Sum.elim_inr, Contact] at he ⊢
  · exact Sum.inl.inj he
  · split at he
    · contradiction
    · exact Sum.inl.inj he
  · split at he
    · contradiction
    · exact Sum.inl.inj he
  · split_ifs at he
    · exact congrArg Subtype.val (Sum.inr.inj he)
    · have hij : i = j := Sum.inl.inj he
      subst j
      cases a <;> cases b <;> grind

-- The middle edges have distinct colors. On each path at least one outer edge
-- avoids all those colors, and its color determines its original endpoint.
private theorem extract {d : ℕ} (f : Port m → Fin n) (hm : 0 < m)
    (hne : ∀ i, f (i, false) ≠ f (i, true)) (c : Site m → Fin d)
    (hc : ∀ x y, c x = c y → Contact f x y) :
    ∃ s : Finset (Fin n), m + s.card ≤ d ∧ ∀ i, f (i, false) ∈ s ∨ f (i, true) ∈ s := by
  let mid (i : Fin m) := c (.inl i)
  have inj : Function.Injective mid := fun i j h => hc (.inl i) (.inl j) h
  have pick (i : Fin m) : ∃ b, c (.inr (i, b)) ≠ mid i := by
    by_contra! h
    exact hne i (hc (.inr (i, false)) (.inr (i, true)) ((h false).trans (h true).symm))
  choose b hb using pick
  let free (i : Fin m) := c (.inr (i, b i))
  let cover (i : Fin m) := f (i, b i)
  have sep : Disjoint (Finset.univ.image mid) (Finset.univ.image free) := by
    rw [Finset.disjoint_left]
    intro t ht hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, -, he⟩ := Finset.mem_image.mp hu
    have hji : j = i := hc (.inr (j, b j)) (.inl i) he
    exact hb j (hji.symm ▸ he)
  have total := Finset.card_le_univ (Finset.univ.image mid ∪ Finset.univ.image free)
  rw [Finset.card_union_of_disjoint sep, Finset.card_image_of_injective _ inj,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at total
  have fact : Function.FactorsThrough cover free := fun i j h =>
    hc (.inr (i, b i)) (.inr (j, b j)) h
  let finNonempty : Nonempty (Fin n) := ⟨cover ⟨0, hm⟩⟩
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff cover).mp fact
  refine ⟨Finset.univ.image cover, ?_, fun i => ?_⟩
  · rw [hg, ← Finset.image_image]
    exact (Nat.add_le_add_left Finset.card_image_le m).trans total
  · have hi : f (i, b i) ∈ Finset.univ.image cover :=
      Finset.mem_image_of_mem cover (Finset.mem_univ i)
    cases h : b i
    · exact Or.inl (h ▸ hi)
    · exact Or.inr (h ▸ hi)

/-! ### Writing the line graph as a simple edge list -/

private abbrev Edges := List (ℕ × ℕ)

-- A row stores the vertex number, path index, middle-edge flag and old endpoint
-- (unused for the middle edge).
private abbrev Row := ℕ × ℕ × Bool × ℕ

private def triple (p : (ℕ × ℕ) × ℕ) : List Row :=
  [(3 * p.2, p.2, true, 0), (3 * p.2 + 1, p.2, false, p.1.1),
    (3 * p.2 + 2, p.2, false, p.1.2)]

private def rows (es : Edges) := es.zipIdx.flatMap triple

private def meet (a b : Row) : Bool :=
  if a.2.2.1 || b.2.2.1 then decide (a.2.1 = b.2.1) else decide (a.2.2.2 = b.2.2.2)

private def keep (p : Row × Row) : Bool := decide (p.1.1 < p.2.1) && meet p.1 p.2

private def links (rs : List Row) : Edges :=
  ((rs.product rs).filter keep).map fun p => (p.1.1, p.2.1)

private def gadget (es : Edges) (k : ℕ) : PartitionIntoCliquesInstance :=
  (3 * es.length, links (rows es), min (3 * es.length) (es.length + k))

private def number : Site m → Fin (3 * m)
  | .inl i => ⟨3 * i.val, by omega⟩
  | .inr (i, false) => ⟨3 * i.val + 1, by omega⟩
  | .inr (i, true) => ⟨3 * i.val + 2, by omega⟩

private def numbering (m : ℕ) : Site m ≃ Fin (3 * m) :=
  Equiv.ofBijective number (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (i | ⟨i, _ | _⟩) (j | ⟨j, _ | _⟩) h <;>
        simp only [number, Fin.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h ⊢ <;>
        first | omega | exact ⟨by omega, trivial⟩
    · simp only [Site, Port, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      omega)

private def row (f : Port m → Fin n) (x : Site m) : Row :=
  ((number x).val, match x with
    | .inl i => (i.val, true, 0)
    | .inr p => (p.1.val, false, (f p).val))

private theorem meet_row (f : Port m → Fin n) (x y : Site m) :
    meet (row f x) (row f y) = true ↔ Contact f x y := by
  cases x <;> cases y <;> simp [meet, row, Contact, Fin.val_inj]

private theorem rows_nodup (es : Edges) : (rows es).Nodup := by
  rw [rows, List.nodup_flatMap]
  constructor
  · intro x _
    simp [triple]
  · have h : es.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) :=
      List.pairwise_map.mp (List.nodup_zipIdx_map_snd es)
    refine h.imp ?_
    intro a b hab r hr hs
    simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at hr hs
    grind

variable {es : Edges}

private def Represents (es : Edges) (f : Port es.length → Fin n) : Prop :=
  ∀ i : Fin es.length, es.get i = ((f (i, false)).val, (f (i, true)).val)

private theorem mem_rows {f : Port es.length → Fin n} (hf : Represents es f) (r : Row) :
    r ∈ rows es ↔ ∃ x, r = row f x := by
  rw [rows, List.mem_flatMap, List.exists_mem_zipIdx']
  constructor
  · rintro ⟨i, hi, h⟩
    let j : Fin es.length := ⟨i, hi⟩
    change r ∈ triple (es.get j, j.val) at h
    rw [hf j] at h
    simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact ⟨.inl j, h⟩
    · exact ⟨.inr (j, false), h⟩
    · exact ⟨.inr (j, true), h⟩
  · rintro ⟨i | ⟨i, _ | _⟩, rfl⟩ <;> refine ⟨i, i.isLt, ?_⟩ <;>
      rw [← List.get_eq_getElem, hf] <;> simp [triple, row, number]

private theorem mem_links {f : Port es.length → Fin n} (hf : Represents es f) (u v : ℕ) :
    (u, v) ∈ links (rows es) ↔ u < v ∧ ∃ x y, (number x).val = u ∧ (number y).val = v ∧
      Contact f x y := by
  rw [links, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    obtain ⟨h, hk⟩ := List.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := List.mem_product.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨x, rfl⟩ := (mem_rows hf a).mp ha
    obtain ⟨y, rfl⟩ := (mem_rows hf b).mp hb
    simp only [keep, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨hk.1, x, y, rfl, rfl, (meet_row f x y).mp hk.2⟩
  · rintro ⟨lt, x, y, rfl, rfl, h⟩
    refine ⟨(row f x, row f y), List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨(mem_rows hf _).mpr ⟨x, rfl⟩, (mem_rows hf _).mpr ⟨y, rfl⟩⟩, ?_⟩, rfl⟩
    rw [keep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lt, (meet_row f x y).mpr h⟩

private theorem adj_gadget {f : Port es.length → Fin n} (hf : Represents es f) (k : ℕ)
    (x y : Site es.length) : (Graph (gadget es k)).Adj (number x) (number y) ↔
      x ≠ y ∧ Contact f x y := by
  have inj : Function.Injective (@number es.length) := (numbering _).injective
  have val (a b : Site es.length) : (number a).val = (number b).val ↔ a = b :=
    Fin.val_inj.trans inj.eq_iff
  have mem (a b : Site es.length) : ((number a).val, (number b).val) ∈ links (rows es) ↔
      (number a).val < (number b).val ∧ Contact f a b := by
    rw [mem_links hf]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨a, b, rfl, rfl, h⟩⟩
    rintro ⟨p, q, hp, hq, h⟩
    rwa [← (val p a).mp hp, ← (val q b).mp hq]
  have symm : Contact f y x ↔ Contact f x y := by cases x <;> cases y <;> exact eq_comm
  simp only [Graph, gadget, edgeGraph, SimpleGraph.fromRel_adj, ne_eq, inj.eq_iff, mem, symm,
    ← or_and_right, ← ne_iff_lt_or_gt, val, and_self_left]

private theorem monopolar {N : ℕ} {G : SimpleGraph (Fin N)} (e : Site m ≃ Fin N)
    (f : Port m → Fin n) (adj : ∀ x y, G.Adj (e x) (e y) ↔ x ≠ y ∧ Contact f x y) :
    IsMonopolar G := by
  let A : Set (Fin N) := Set.range fun i => e (.inl i)
  refine ⟨A, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ h
    obtain ⟨hne, he⟩ := (adj (.inl i) (.inl j)).mp h
    exact hne (congrArg Sum.inl (show i = j from he))
  · have port (x : ↥Aᶜ) : ∃ p : Port m, e (.inr p) = x.val := by
      obtain ⟨i | p, hx⟩ := e.surjective x.val
      · exact (x.property ⟨i, hx⟩).elim
      · exact ⟨p, hx⟩
    choose p hp using port
    have outer (x y : ↥Aᶜ) : (G.induce Aᶜ).Adj x y ↔ x ≠ y ∧ f (p x) = f (p y) := by
      rw [SimpleGraph.induce_adj, ne_eq, ← Subtype.val_inj, ← hp x, ← hp y, adj,
        e.injective.eq_iff]
      rfl
    rintro x y hxy ⟨w⟩
    refine (outer x y).mpr ⟨hxy, ?_⟩
    clear hxy
    induction w with
    | nil => rfl
    | cons h _ ih => exact ((outer _ _).mp h).2.trans ih

private theorem wellFormed {f : Port es.length → Fin n} (hf : Represents es f)
    (hne : ∀ i, f (i, false) ≠ f (i, true)) (hm : 0 < es.length) (k : ℕ) :
    LineGraphWellFormed (gadget es k) := by
  refine ⟨⟨⟨?_, ?_⟩, by simp [gadget, hm], min_le_left _ _⟩,
    lineGraphOf (numbering _) f hne (adj_gadget hf k)⟩
  · have unique (a b : Row) (ha : a ∈ rows es) (hb : b ∈ rows es) (h : a.1 = b.1) :
        a = b := by
      obtain ⟨x, rfl⟩ := (mem_rows hf _).mp ha
      obtain ⟨y, rfl⟩ := (mem_rows hf _).mp hb
      exact congrArg (row f) ((numbering _).injective (Fin.ext h))
    apply List.Nodup.map_on _ (((rows_nodup es).product (rows_nodup es)).filter keep)
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_filter.mp hab).1
    obtain ⟨hc, hd⟩ := List.mem_product.mp (List.mem_filter.mp hcd).1
    exact Prod.ext (unique a c ha hc (Prod.mk.inj h).1) (unique b d hb hd (Prod.mk.inj h).2)
  · rintro ⟨u, v⟩ h
    obtain ⟨lt, x, y, rfl, rfl, -⟩ := (mem_links hf u v).mp h
    exact ⟨(number x).isLt, (number y).isLt, lt.ne, fun hr =>
      lt.not_gt ((mem_links hf _ _).mp hr).1⟩

private theorem gadget_iff {f : Port es.length → Fin n} (hf : Represents es f)
    (hne : ∀ i, f (i, false) ≠ f (i, true)) (hm : 0 < es.length) {k : ℕ} (hk : k ≤ n) :
    (LineGraphWellFormed (gadget es k) ∧ PartitionIntoCliquesFeasible (gadget es k)) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ ∀ i, f (i, false) ∈ s ∨ f (i, true) ∈ s := by
  rw [and_iff_right (wellFormed hf hne hm k)]
  let e := numbering es.length
  constructor
  · rintro ⟨d, hd, c, hc⟩
    have same (x y : Site es.length) (h : c (e x) = c (e y)) : Contact f x y := by
      by_cases he : x = y
      · subst y
        cases x <;> rfl
      exact ((adj_gadget hf k x y).mp (hc _ h (show c (e y) = c (e y) from rfl)
        (e.injective.ne he))).2
    obtain ⟨s, hs, hit⟩ := extract f hm hne (c ∘ e) same
    have hsk : s.card ≤ k := Nat.le_of_add_le_add_left (hs.trans (hd.trans (min_le_right _ _)))
    obtain ⟨t, sub, ht⟩ := Finset.exists_superset_card_eq hsk (by simpa using hk)
    exact ⟨t, ht, fun i => (hit i).imp (@sub _) (@sub _)⟩
  · rintro ⟨s, hs, hit⟩
    -- Above the vertex count, the singleton partition suffices.
    rcases le_total (3 * es.length) (es.length + k) with h | h
    · refine ⟨3 * es.length, le_min le_rfl h, id, fun _ _ hx _ hy hne' => ?_⟩
      exact (hne' (Eq.trans hx (Eq.symm hy))).elim
    obtain ⟨c, hc⟩ := assign f s hit
    refine ⟨es.length + s.card, by rw [hs]; exact le_min h le_rfl,
      c ∘ e.symm, fun j a ha b hb hab => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    have he : c (e.symm (e x)) = c (e.symm (e y)) := Eq.trans ha (Eq.symm hb)
    rw [e.symm_apply_apply, e.symm_apply_apply] at he
    exact (adj_gadget hf k x y).mpr ⟨fun h => hab (congrArg e h), hc x y he⟩

/-! ### Converting the parsed VERTEX COVER instance -/

open DensestKSubgraph (DensestKSubgraphInstance)

-- The parser supplies the vertex count, edges and exact cover size; its last
-- field is irrelevant. An edgeless graph needs a separate positive-budget output.
private def convertInstance (p : DensestKSubgraphInstance) : PartitionIntoCliquesInstance :=
  if decide (p.1 < p.2.2.1) then (0, [], 0)
  else if decide (p.2.1.length = 0) then gadget [(0, 1)] 1
  else gadget p.2.1 p.2.2.1

private theorem edgelessYes :
    (LineGraphWellFormed (gadget [(0, 1)] 1) ∧ PartitionIntoCliquesFeasible (gadget [(0, 1)] 1)) ∧
      IsMonopolar (Graph (gadget [(0, 1)] 1)) := by
  let f : Port 1 → Fin 2 := fun p => if p.2 then 1 else 0
  have rep : Represents [(0, 1)] f := by intro i; fin_cases i; rfl
  have hne (i : Fin 1) : f (i, false) ≠ f (i, true) := by change (0 : Fin 2) ≠ 1; decide
  refine ⟨?_, monopolar (numbering _) f (adj_gadget rep 1)⟩
  exact (gadget_iff rep hne (by decide) (by decide)).mpr
    ⟨{0}, rfl, fun _ => Or.inl (Finset.mem_singleton_self _)⟩

private theorem represents_edgesOfBits (n : ℕ) (bits : List Bool) :
    ∃ f : Port (edgesOfBits n bits).length → Fin n, Represents (edgesOfBits n bits) f ∧
      ∀ i, f (i, false) < f (i, true) := by
  let es := edgesOfBits n bits
  have bounds (i : Fin es.length) : (es.get i).1 < (es.get i).2 ∧ (es.get i).2 < n :=
    edge_increasing (List.get_mem es i)
  let f : Port es.length → Fin n := fun (i, b) =>
    if b then ⟨(es.get i).2, (bounds i).2⟩
    else ⟨(es.get i).1, (bounds i).1.trans (bounds i).2⟩
  exact ⟨f, fun _ => rfl, fun i => (bounds i).1⟩

private theorem convert_correct {k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bits) = partitionIntoCliquesLineGraphTriangleFreeDec
      (bitEncode (convertInstance (n, edgesOfBits n bits, k, k.choose 2))) := by
  apply Bool.eq_iff_iff.mpr
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb, KGVerify.cover_iff]
  simp only [partitionIntoCliquesLineGraphTriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [convertInstance, decide_eq_true_eq]
  by_cases hk : n < k
  · rw [ite_eq_left hk]
    refine iff_of_false ?_ (fun h => Nat.lt_irrefl 0 h.1.1.2.1)
    rintro ⟨s, hs, -⟩
    exact hk.not_ge (by simpa [hs] using Finset.card_le_univ s)
  rw [ite_eq_right hk]
  obtain ⟨f, rep, lt⟩ := represents_edgesOfBits n bits
  have cover (s : Finset (Fin n)) : KGVerify.SetOk .cover n bits s ↔
      ∀ i, f (i, false) ∈ s ∨ f (i, true) ∈ s := by
    constructor
    · intro h i
      have he := List.get_mem (edgesOfBits n bits) i
      rw [rep i] at he
      have ha := (mem_edges hb (lt i) (f (i, true)).isLt).mp he
      simpa [KGVerify.Mode.ok, ha] using h _ _ (lt i)
    · intro h u v huv
      cases ha : adjBits n bits u v
      · simp [KGVerify.Mode.ok]
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_edges hb huv v.isLt).mpr ha)
      have he : ((f (i, false)).val, (f (i, true)).val) = (u.val, v.val) := (rep i).symm.trans hi
      simpa [KGVerify.Mode.ok, Fin.ext (Prod.mk.inj he).1, Fin.ext (Prod.mk.inj he).2] using h i
  simp_rw [cover]
  split
  · rename_i hz
    rw [iff_true_intro edgelessYes.1, iff_true]
    obtain ⟨s, -, hs⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin n)))
      (n := k) (by simp) (by simpa using Nat.le_of_not_lt hk)
    refine ⟨s, hs, fun i => ?_⟩
    have hi : i.val < (edgesOfBits n bits).length := i.isLt
    omega
  · rename_i hz
    exact (gadget_iff rep (fun i => (lt i).ne) (Nat.pos_of_ne_zero hz)
      (Nat.le_of_not_lt hk)).symm

/-! ### Polynomial time on the canonical encoding -/

private theorem polyRows : PolyRaw rows := by
  have ht : PolyRaw triple := by
    have i : PolyRaw (fun p : (ℕ × ℕ) × ℕ => p.2) := PolyRaw.snd
    have j := (PolyRaw.const 3).natMul i
    have left := (PolyRaw.fst (α := ℕ × ℕ) (β := ℕ)).comp PolyRaw.fst
    have right := (PolyRaw.fst (α := ℕ × ℕ) (β := ℕ)).comp PolyRaw.snd
    exact (j.pair (i.pair (PolyRaw.pair (.const true) (.const 0)))).cons
      (((j.natAdd (.const 1)).pair (i.pair (PolyRaw.pair (.const false) left))).cons
        (((j.natAdd (.const 2)).pair (i.pair (PolyRaw.pair (.const false) right))).singleton))
  exact PolyRaw.listFlatMapIdx (h := fun es : Edges => es) (f := fun _ => triple)
    PolyRaw.id (PolyRaw.snd.comp ht)

private theorem polyKeep : PolyRaw keep := by
  have a : PolyRaw (fun p : Row × Row => p.1) := PolyRaw.fst
  have b : PolyRaw (fun p : Row × Row => p.2) := PolyRaw.snd
  have lt := ((a.comp .fst).pair (b.comp .fst)).comp .natLt
  have onPath := ((a.comp .snd_fst).pair (b.comp .snd_fst)).comp .natEq
  have middle := PolyRaw.boolOp Bool.or ((a.comp .snd_snd).comp .fst) ((b.comp .snd_snd).comp .fst)
  have same := (((a.comp .snd_snd).comp .snd).pair ((b.comp .snd_snd).comp .snd)).comp .natEq
  exact PolyRaw.boolOp Bool.and lt (middle.ite onPath same)

private theorem polyLinks : PolyRaw links := by
  have pairsRaw : PolyRaw (fun rs : List Row => rs.product rs) := by
    exact PolyRaw.listFlatMap (h := fun rs : List Row => rs)
      (f := fun rs a => rs.map fun b => (a, b)) PolyRaw.id
      (PolyRaw.listMap (h := fun p : List Row × Row => p.1) (f := fun p b => (p.2, b))
        PolyRaw.fst ((PolyRaw.fst.comp .snd).pair .snd))
  let emit (p : Row × Row) := if keep p then [(p.1.1, p.2.1)] else []
  have step : PolyRaw emit := polyKeep.ite
    (((PolyRaw.fst.comp .fst).pair .snd_fst).singleton) .nil
  refine (pairsRaw.listFlatMap (f := fun _ => emit) (PolyRaw.snd.comp step)).congr fun rs => ?_
  unfold links
  induction rs.product rs with
  | nil => rfl
  | cons p ps ih => cases he : keep p <;> simp [emit, he, ih]

private theorem polyConvert : PolyRaw convertInstance := by
  have nRaw : PolyRaw (fun p : DensestKSubgraphInstance => p.1) := .fst
  have esRaw : PolyRaw (fun p : DensestKSubgraphInstance => p.2.1) := .snd_fst
  have kRaw : PolyRaw (fun p : DensestKSubgraphInstance => p.2.2.1) := PolyRaw.snd_snd.comp .fst
  have mRaw := esRaw.comp .length
  have count := (PolyRaw.const 3).natMul mRaw
  have budget := mRaw.natAdd kRaw
  have cap : PolyRaw (fun p : DensestKSubgraphInstance =>
      min (3 * p.2.1.length) (p.2.1.length + p.2.2.1)) := by
    refine (((budget.pair count).comp .natLt).ite budget count).congr fun p => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  exact ((nRaw.pair kRaw).comp .natLt).ite (.const (0, [], 0))
    (((mRaw.pair (.const 0)).comp .natEq).ite (.const (gadget [(0, 1)] 1))
      (count.pair (((esRaw.comp polyRows).comp polyLinks).pair cap)))

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte polyIsEmpty)

-- Only the empty string and encoded converter outputs reach the target decision problem.
private theorem fromSat {D : Cslib.Complexity.DecisionProblem} (empty : D [] = false)
    (agree : ∀ n bits k,
      let y := bitEncode (convertInstance (n, edgesOfBits n bits, k, k.choose 2))
      partitionIntoCliquesLineGraphTriangleFreeDec y = D y) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec D := by
  refine satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans ?_))
  obtain ⟨F, hF, spec⟩ := polyConvert
  -- The parser's failure output is empty. Never pass it to a raw map, which
  -- promises correctness only on genuine encodings.
  let run (x : List Bool) := if x.isEmpty then x else F x
  refine ⟨run ∘ cliqueToDensest,
    isPolyTime_cliqueToDensest.comp (polyIte polyIsEmpty polyId hF), fun x => ?_⟩
  have bad : D (run []) = false := empty
  simp only [Function.comp_apply, cliqueToDensest]
  cases hx : decodeKG x with
  | none => exact (kgDec_of_decodeKG_eq_none hx).trans bad.symm
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases hb : bits.length = (pairs n).length
    · have ok (p : DensestKSubgraphInstance) :
          run (bitEncode p) = bitEncode (convertInstance p) := by
        have hne : (bitEncode p).isEmpty = false := by
          rw [PolyRaw.encode_prod]
          cases bitEncode p.1 <;> rfl
        simp only [run, hne, Bool.false_eq_true, ↓reduceIte, spec]
      simp only [hb, ↓reduceIte, ok]
      exact (convert_correct hb).trans (agree n bits k)
    · apply Bool.eq_iff_iff.mpr
      simp [hb, bad, vertexCoverDec, kgDec_encodeKG_eq_true]

end

/-- **SAT reduces to PARTITION INTO CLIQUES on line graphs of triangle-free graphs.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Munaro (2017); Garey and Johnson (1979), [GT15]; ISGCI,
class `gc_708`. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesLineGraphTriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesLineGraphTriangleFreeDec :=
  fromSat rfl (fun _ _ _ => rfl)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar

open PartitionIntoCliquesLineGraphTriangleFree PartitionIntoCliques BitstringEncoding

/-- **SAT reduces to PARTITION INTO CLIQUES on monopolar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Barbato and Bezzi (2021); Garey and Johnson (1979), [GT15];
ISGCI, class `gc_1272`. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesMonopolar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesMonopolarDec := by
  refine fromSat rfl fun n bits k => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [partitionIntoCliquesLineGraphTriangleFreeDec, partitionIntoCliquesMonopolarDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  simp only [convertInstance, decide_eq_true_eq]
  refine and_congr ?_ Iff.rfl
  split
  · simp [LineGraphWellFormed, MonopolarWellFormed, WellFormed]
  split
  · obtain ⟨⟨line, -⟩, mono⟩ := edgelessYes
    exact iff_of_true line ⟨line.1, mono⟩
  · rename_i hm
    obtain ⟨f, rep, lt⟩ := represents_edgesOfBits n bits
    have line := wellFormed rep (fun i => (lt i).ne) (Nat.pos_of_ne_zero hm) k
    exact iff_of_true line ⟨line.1, monopolar (numbering _) f (adj_gadget rep k)⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar
