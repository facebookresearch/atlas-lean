/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to graph inference from a walk on subcubic trees

The decision problem uses an edge-coloured tree with a bound on its number of edges.
The prescribed trace must be realised by a walk visiting every edge.

Source:
O. Maruyama and S. Miyano, "Graph inference from a walk for trees of bounded degree 3 is
NP-complete", in *Mathematical Foundations of Computer Science 1995*, Lecture Notes in Computer
Science 969, Springer (1995), 257-266, doi:10.1007/3-540-60246-1_132 (Theorem 1; full version:
RIFIS Technical Report 94, Kyushu University (1994));
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MINIMUM GRAPH INFERENCE.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open GraphColoring.Hardness GraphColoring.Transducer

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Query := ℕ → Option (Fin 3)

-- Rail i arrives at slot i. The other three symbols at i are optional two-step detours.
private def rail (i : ℕ) := 4 * i
private def mark (i : ℕ) (k : Fin 3) := 4 * i + k.val + 1

private def cell (i : ℕ) (a : Option (Fin 3)) : List ℕ :=
  match a with
  | none => [rail (i + 1)]
  | some k => [mark i k, mark i k, rail (i + 1)]

private def outward (n : ℕ) (q : Query) : List ℕ :=
  rail 0 :: (List.range n).flatMap (fun i => cell i (q i))

private def trip (n : ℕ) (q : Query) : List ℕ :=
  outward n q ++ (outward n q).reverse

private def probe (j : ℕ) (k : Fin 3) : Query := fun i => if i = j then some k else none

private def ask (e : ℕ → Edge) (v : ℕ) : Query := fun i =>
  if v = (e i).1 then some 0 else if v = (e i).2 then some 1 else none

-- Probe each marker separately, then ask for the two endpoints along their entire tracks.
private def queries (n : ℕ) (e : ℕ → Edge) : List Query :=
  (List.range n).flatMap fun i =>
    [probe i 0, probe i 1, probe i 2, ask e (e i).1, ask e (e i).2]

private def instanceOf (n : ℕ) (e : ℕ → Edge) : GraphInferenceInstance :=
  ((queries n e).flatMap (trip n), 6 * n + 3)

section Trace

variable {V : Type} {G : SimpleGraph V} {c : Sym2 V → ℕ} {u v w : V} {a : ℕ}

private def Step (G : SimpleGraph V) (c : Sym2 V → ℕ) (u : V) (a : ℕ) (v : V) :=
  G.Adj u v ∧ c s(u, v) = a

private theorem Step.rev (h : Step G c u a v) : Step G c v a u :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

private def Trace (G : SimpleGraph V) (c : Sym2 V → ℕ) : V → List ℕ → V → Prop
  | u, [], v => u = v
  | u, a :: l, v => ∃ w, Step G c u a w ∧ Trace G c w l v

private theorem trace_walk {l : List ℕ} :
    Trace G c u l v ↔ ∃ p : G.Walk u v, p.edges.map c = l := by
  induction l generalizing u with
  | nil =>
    constructor
    · intro h
      change u = v at h
      subst u
      exact ⟨.nil, rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact rfl
      | cons _ _ => simp at hp
  | cons a l ih =>
    constructor
    · rintro ⟨x, ⟨h, rfl⟩, ht⟩
      obtain ⟨p, hp⟩ := ih.mp ht
      exact ⟨.cons h p, by simp [hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons h p =>
        obtain ⟨hc, ht⟩ := List.cons.inj hp
        exact ⟨_, ⟨h, hc⟩, ih.mpr ⟨p, ht⟩⟩

private theorem trace_append {l r : List ℕ} : Trace G c u (l ++ r) v ↔
    ∃ x, Trace G c u l x ∧ Trace G c x r v := by
  induction l generalizing u with
  | nil => simp [Trace]
  | cons a l ih =>
    simp only [List.cons_append, Trace, ih]
    constructor
    · rintro ⟨x, h, y, f, g⟩; exact ⟨y, ⟨x, h, f⟩, g⟩
    · rintro ⟨y, ⟨x, h, f⟩, g⟩; exact ⟨x, h, y, f, g⟩

private theorem trace_at {n : ℕ} {l : List Query} (h : Trace G c u (l.flatMap (trip n)) v)
    {q : Query} (hq : q ∈ l) : ∃ x y, Trace G c x (outward n q) y := by
  induction l generalizing u with
  | nil => simp at hq
  | cons p l ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨z, hp, hz⟩ := trace_append.mp h
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨y, hy, -⟩ := trace_append.mp hp
      exact ⟨u, y, hy⟩
    · exact ih hz hq

private theorem outward_succ (n : ℕ) (q : Query) :
    outward (n + 1) q = outward n q ++ cell n (q n) := by simp [outward, List.range_succ]

private theorem trace_cell {i : ℕ} {k : Fin 3} : Trace G c u (cell i (some k)) v ↔
    ∃ x y, Step G c u (mark i k) x ∧ Step G c y (mark i k) x ∧ Step G c y (rail (i + 1)) v := by
  simp only [cell, Trace, exists_eq_right]
  exact ⟨fun ⟨x, h, y, g, f⟩ => ⟨x, y, h, g.rev, f⟩,
    fun ⟨x, y, h, g, f⟩ => ⟨x, h, y, g.rev, f⟩⟩

private def Track (G : SimpleGraph V) (c : Sym2 V → ℕ) (n : ℕ) (q : Query) (a : ℕ → V) :=
  (∀ i ≤ n, ∃ y, Step G c (a i) (rail i) y) ∧
  (∀ i < n, Trace G c (a i) (cell i (q i)) (a (i + 1)))

private theorem trace_track {n : ℕ} {q : Query} (h : Trace G c u (outward n q) v) :
    ∃ a, Track G c n q a ∧ a n = v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨x, hx, he⟩ := h
    change x = v at he
    subst x
    refine ⟨fun _ => v, ⟨?_, fun i hi => by omega⟩, rfl⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨u, hx.rev⟩
  | succ n ih =>
    rw [outward_succ] at h
    obtain ⟨z, hz, ht⟩ := trace_append.mp h
    obtain ⟨a, ⟨hin, hout⟩, rfl⟩ := ih hz
    refine ⟨fun i => if i ≤ n then a i else v, ⟨?_, ?_⟩, by simp⟩
    · intro i hi
      by_cases hle : i ≤ n
      · simpa only [ite_eq_left hle] using hin i hle
      obtain rfl : i = n + 1 := by omega
      simp only [ite_eq_right hle]
      cases hk : q n with
      | none =>
        simp only [hk, cell, Trace, exists_eq_right] at ht
        exact ⟨_, ht.rev⟩
      | some k =>
        rw [hk] at ht
        obtain ⟨_, y, -, -, hy⟩ := trace_cell.mp ht
        exact ⟨y, hy.rev⟩
    · intro i hi
      simp only [ite_eq_left (show i ≤ n by omega)]
      by_cases hlt : i < n
      · rw [ite_eq_left (show i + 1 ≤ n by omega)]
        exact hout i hlt
      obtain rfl : i = n := by omega
      simpa using ht

end Trace

section Realisation

-- Restrict to the walked edges before transporting the tree to a finite ordinal.
open Classical in
private theorem realise {V : Type} [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℕ}
    {v : V} {x : List ℕ} {K : ℕ} (ht : G.IsTree) (hd : ∀ u, G.degree u ≤ 3)
    (hb : Fintype.card V ≤ K + 1) (hx : Trace G c v x v) : GraphInferenceFeasible (x, K) := by
  obtain ⟨w, hw⟩ := trace_walk.mp hx
  let S := w.toSubgraph
  let m := Fintype.card S.verts
  let e : Fin m ≃ S.verts := (Fintype.equivFin S.verts).symm
  let H := S.coe.comap e
  let f : H ≃g S.coe := SimpleGraph.Iso.comap e S.coe
  let g := S.hom.comp f.toHom
  let p := w.mapToSubgraph.map f.symm.toHom
  have hg : Function.Injective g := SimpleGraph.Subgraph.hom_injective.comp f.injective
  have hp : p.edges.map (Sym2.map g) = w.edges := by
    have hw' := congrArg SimpleGraph.Walk.edges w.map_mapToSubgraph_hom
    rw [SimpleGraph.Walk.edges_map] at hw'
    refine Eq.trans ?_ hw'
    simp only [p, SimpleGraph.Walk.edges_map, List.map_map]
    congr 1
    funext a
    refine Sym2.inductionOn a fun a b => ?_
    simp only [Function.comp_apply, Sym2.map_mk]
    change s(S.hom (f (f.symm a)), S.hom (f (f.symm b))) = s(S.hom a, S.hom b)
    rw [f.apply_symm_apply, f.apply_symm_apply]
  have ht' : H.IsTree := f.isTree_iff.mpr ⟨w.toSubgraph_connected, ht.2.subgraph S⟩
  refine ⟨m, H, c ∘ Sym2.map g, ht', ?_, ?_, _, _, p, ?_, ?_⟩
  · intro u
    rw [← f.degree_eq, SimpleGraph.Subgraph.coe_degree]
    exact (S.degree_le _).trans (hd _)
  · have hm : m ≤ Fintype.card V := Fintype.card_le_of_injective
      (fun a : S.verts => (a : V)) Subtype.val_injective
    have h := ht'.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    change H.edgeSet.ncard ≤ K
    omega
  · intro a ha
    have ha' : Sym2.map g a ∈ w.edges := by
      rw [← w.mem_edges_toSubgraph]
      revert ha
      refine Sym2.inductionOn a fun u z h => ?_
      rw [Sym2.map_mk]
      exact SimpleGraph.Subgraph.mem_edgeSet.mpr (f.toHom.map_rel' h)
    rw [← hp] at ha'
    obtain ⟨b, hmem, eq⟩ := List.mem_map.mp ha'
    have inj : Function.Injective (Sym2.map g) := by
      intro a b
      refine Sym2.inductionOn a fun u z => Sym2.inductionOn b fun t l => ?_
      simp only [Sym2.map_mk, Sym2.eq_iff, hg.eq_iff]
      exact id
    rwa [← inj eq]
  · simpa only [List.map_map] using (congrArg (List.map c) hp).trans hw

-- Each of three arms has n+1 spine vertices and n pendant vertices.
private abbrev Child (n : ℕ) := Fin 3 × (Fin (n + 1) ⊕ Fin n)
private abbrev Vertex (n : ℕ) := Option (Child n)

variable {n : ℕ}

private def stem (k : Fin 3) (i : Fin (n + 1)) : Vertex n := some (k, .inl i)

private def parent : Child n → Vertex n
  | (k, .inl i) => if i.val = 0 then none else stem k ⟨i.val - 1, by omega⟩
  | (k, .inr i) => stem k i.castSucc

private def height : Vertex n → ℕ
  | none => 0
  | some (_, .inl i) => 2 * i.val + 1
  | some (_, .inr i) => 2 * i.val + 2

private theorem lower (p : Child n) : height (parent p) < height (some p) := by
  rcases p with ⟨k, i | i⟩
  · by_cases hi : i.val = 0
    · simp only [parent, ite_eq_left hi, height]; omega
    · simp only [parent, ite_eq_right hi, stem, height]; omega
  · simp [parent, stem, height]

private def link (p : Child n) := s(parent p, some p)

private theorem link_inj : Function.Injective (link (n := n)) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with h | ⟨h₁, h₂⟩
  · exact Option.some.inj h.2
  · have hp := lower p
    rw [h₁, h₂] at hp
    exact ((lower q).not_ge hp.le).elim

private def comb (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := ∃ p, s(u, v) = link p
  symm := ⟨fun u v h => by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨by
    rintro v ⟨p, h⟩
    have he : parent p = some p := by
      rcases Sym2.eq_iff.mp h with ⟨a,b⟩ | ⟨b,a⟩ <;> exact a.symm.trans b
    exact (lower p).ne (congrArg height he)⟩

private theorem comb_tree (n : ℕ) : (comb n).IsTree := by
  have reaches (v : Vertex n) : (comb n).Reachable none v := by
    induction v using (measure (height (n := n))).wf.induction with
    | h v ih =>
      cases v with
      | none => exact SimpleGraph.Reachable.rfl
      | some p =>
        have ha : (comb n).Adj (parent p) (some p) := ⟨p, rfl⟩
        exact (ih (parent p) (lower p)).trans ha.reachable
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => (reaches u).symm.trans (reaches v)⟩, ?_⟩
  let f : Child n → (comb n).edgeSet := fun p => ⟨link p, ⟨p, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => link_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨e, he⟩
    suffices ∃ p, link p = e from this.imp fun p hp => Subtype.ext hp
    revert he
    exact Sym2.inductionOn e fun _ _ h => h.imp fun _ hp => hp.symm
  rw [← Nat.card_congr (Equiv.ofBijective _ hf)]
  simp only [Vertex, Nat.card_eq_fintype_card, Fintype.card_option]

open Classical in
private theorem comb_degree (v : Vertex n) : (comb n).degree v ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | none =>
    apply le_trans (b := (Finset.univ.image fun k : Fin 3 => stem (n := n) k 0).card)
    · apply Finset.card_le_card
      intro w hw
      obtain ⟨⟨k, i | i⟩, h⟩ := ((comb n).mem_neighborFinset _ _).mp hw
      · rcases Sym2.eq_iff.mp h with ⟨ha, rfl⟩ | ⟨ha, -⟩
        · have hi : i = 0 := by simpa [parent, stem] using ha
          subst i
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        · cases ha
      · simp [link, parent, stem] at h
    · exact Finset.card_image_le.trans (by simp)
  | some p =>
    let nxt : Vertex n := some (p.1, .inl ⟨min (height (some p) / 2 + 1) n, by omega⟩)
    let tip : Vertex n := if h : height (some p) / 2 < n then
      some (p.1, .inr ⟨_, h⟩) else none
    apply le_trans _ (Finset.card_le_three (a := parent p) (b := nxt) (c := tip))
    apply Finset.card_le_card
    intro w hw
    obtain ⟨q, h⟩ := ((comb n).mem_neighborFinset _ _).mp hw
    rcases Sym2.eq_iff.mp h with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      rcases q with ⟨k, i | i⟩
      · left
        simp only [parent] at hp
        split at hp
        · cases hp
        · obtain rfl := Option.some.inj hp
          simp [nxt, height, Fin.ext_iff]
          omega
      · right
        obtain rfl := Option.some.inj hp
        have he : height (some (k, .inl i.castSucc) : Vertex n) / 2 = i.val := by
          simp only [height, Fin.val_castSucc]
          omega
        simp [tip, he, i.isLt]
    · obtain rfl := Option.some.inj hp
      exact Finset.mem_insert_self _ _

private def ink (e : ℕ → Edge) (f : ℕ → Fin 3) (i : ℕ) (k : Fin 3) : Fin 3 :=
  if k = f (e i).1 then 0 else if k = f (e i).2 then 1 else 2

private def paint (e : ℕ → Edge) (f : ℕ → Fin 3) : Child n → ℕ
  | (_, .inl i) => rail i
  | (k, .inr i) => mark i (ink e f i k)

private noncomputable def dye (e : ℕ → Edge) (f : ℕ → Fin 3) : Sym2 (Vertex n) → ℕ :=
  Function.extend link (paint e f) (fun _ => 0)

private theorem painted (e : ℕ → Edge) (f : ℕ → Fin 3) (p : Child n) :
    Step (comb n) (dye e f) (parent p) (paint e f p) (some p) :=
  ⟨⟨p, rfl⟩, link_inj.extend_apply (paint e f) _ p⟩

private theorem along {q : Query} {e : ℕ → Edge} {f : ℕ → Fin 3} {k : Fin 3}
    (hq : ∀ i < n, ∀ l, q i = some l → ink e f i k = l) (j : ℕ) (hj : j ≤ n) :
    Trace (comb n) (dye e f) none (outward j q) (stem k ⟨j, by omega⟩) := by
  induction j with
  | zero =>
    exact ⟨_, painted e f (n := n) (k, .inl 0), rfl⟩
  | succ j ih =>
    rw [outward_succ]
    refine trace_append.mpr ⟨_, ih (by omega), ?_⟩
    have ha : Step (comb n) (dye e f) (stem k ⟨j, by omega⟩) (rail (j + 1))
        (stem k ⟨j + 1, by omega⟩) := by
      simpa [parent, paint, stem] using painted e f (n := n) (k, .inl ⟨j + 1, by omega⟩)
    cases he : q j with
    | none => exact ⟨_, ha, rfl⟩
    | some l =>
      rw [← hq j (by omega) l he]
      have hm := painted e f (n := n) (k, .inr ⟨j, by omega⟩)
      exact trace_cell.mpr ⟨_, _, hm, hm, ha⟩

private theorem arm_for_query {e : ℕ → Edge} {f : ℕ → Fin 3}
    (hf : ∀ i < n, f (e i).1 ≠ f (e i).2) {q : Query} (hq : q ∈ queries n e) :
    ∃ k, ∀ i < n, ∀ l, q i = some l → ink e f i k = l := by
  have vertex (v : ℕ) : ∀ i < n, ∀ l, ask e v i = some l → ink e f i (f v) = l := by
    intro i hi l
    unfold ask
    split
    · rename_i h; simp [ink, h]
    · split
      · rename_i h; simp [ink, h, (hf i hi).symm]
      · simp
  obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp hq
  have single (a : Fin 3) : ∃ k, ∀ i < n, ∀ l, probe j a i = some l → ink e f i k = l := by
    have pick : ∀ x y : Fin 3, x ≠ y → ∀ z : Fin 3, ∃ k : Fin 3,
        (if k = x then (0 : Fin 3) else if k = y then 1 else 2) = z := by decide
    obtain ⟨k, hk⟩ := pick _ _ (hf j (List.mem_range.mp hj)) a
    refine ⟨k, fun i _ l h => ?_⟩
    by_cases hij : i = j
    · subst i
      simp only [probe, ite_true, Option.some.injEq] at h
      exact hk.trans h
    · simp [probe, hij] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact single 0
  · exact single 1
  · exact single 2
  · exact ⟨_, vertex _⟩
  · exact ⟨_, vertex _⟩

end Realisation

private theorem of_coloring {n : ℕ} {e : ℕ → Edge} (f : ℕ → Fin 3)
    (hf : ∀ i < n, f (e i).1 ≠ f (e i).2) : GraphInferenceFeasible (instanceOf n e) := by
  have all (l : List Query) (hl : ∀ q ∈ l, q ∈ queries n e) :
      Trace (comb n) (dye e f) none (l.flatMap (trip n)) none := by
    induction l with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons]
      refine trace_append.mpr ⟨none, ?_, ih (fun a ha => hl a (List.mem_cons_of_mem q ha))⟩
      obtain ⟨k, hk⟩ := arm_for_query hf (hl q List.mem_cons_self)
      have h := along hk n le_rfl
      obtain ⟨p, hp⟩ := trace_walk.mp h
      exact trace_append.mpr ⟨_, h, trace_walk.mpr ⟨p.reverse, by simp [← hp]⟩⟩
  exact realise (comb_tree n) comb_degree (by simp [Vertex, Child]; omega)
    (all (queries n e) fun _ h => h)

section Counting

variable {m n : ℕ} {G : SimpleGraph (Fin m)} {c : Sym2 (Fin m) → ℕ}
  {v x y : Fin m} {i j : ℕ} {k l : Fin 3}

private theorem mark_inj (h : mark i k = mark j l) : i = j ∧ k = l := by
  unfold mark at h
  constructor <;> omega

private theorem rail_ne_mark (i j : ℕ) (k : Fin 3) : rail i ≠ mark j k := by
  unfold rail mark
  omega

private def Full (G : SimpleGraph (Fin m)) (c : Sym2 (Fin m) → ℕ) (v : Fin m)
    (i : ℕ) (k : Fin 3) :=
  ∃ a b d, Step G c v (rail i) a ∧ Step G c v (rail (i + 1)) b ∧ Step G c v (mark i k) d

private theorem Step.ne {a b : ℕ} (h : Step G c v a x) (g : Step G c v b y) (hne : a ≠ b) :
    x ≠ y := by
  rintro rfl
  exact hne (h.2.symm.trans g.2)

open Classical in
private theorem Full.only (hd : ∀ v, G.degree v ≤ 3) (h : Full G c v i k) :
    ∃ b, ∀ a y, Step G c v a y → a = rail i ∨ (a = rail (i + 1) ∧ y = b) ∨ a = mark i k := by
  obtain ⟨x, b, d, hx, hb, hd'⟩ := h
  have hxb := hx.ne hb (by unfold rail; omega)
  have hxd := hx.ne hd' (rail_ne_mark _ _ _)
  have hbd := hb.ne hd' (rail_ne_mark _ _ _)
  have hs : ({x, b, d} : Finset (Fin m)) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hx.1, hb.1, hd'.1]
    · simpa [hxb, hxd, hbd] using hd v
  refine ⟨b, fun a y hy => ?_⟩
  have hm : y ∈ ({x, b, d} : Finset (Fin m)) := by rw [hs]; simpa using hy.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl (hy.2.symm.trans hx.2)
  · exact Or.inr (Or.inl ⟨hy.2.symm.trans hb.2, rfl⟩)
  · exact Or.inr (Or.inr (hy.2.symm.trans hd'.2))

open Classical in
private theorem Full.label (hd : ∀ v, G.degree v ≤ 3) (h : Full G c v i k)
    (g : Step G c v (mark j l) x) : j = i ∧ l = k := by
  obtain ⟨_, ht⟩ := h.only hd
  rcases ht _ _ g with h | ⟨h, -⟩ | h
  · exact (rail_ne_mark _ _ _ h.symm).elim
  · exact (rail_ne_mark _ _ _ h.symm).elim
  · exact mark_inj h

open Classical in
private theorem Full.exit (hd : ∀ v, G.degree v ≤ 3) (h : Full G c v i k)
    (hx : Step G c v (rail (i + 1)) x) (hy : Step G c v (rail (i + 1)) y) : x = y := by
  obtain ⟨b, hb⟩ := h.only hd
  have he : ∀ z, Step G c v (rail (i + 1)) z → z = b := by
    intro z hz
    rcases hb _ z hz with e | ⟨-, r⟩ | e
    · unfold rail at e; omega
    · exact r
    · exact (rail_ne_mark _ _ _ e).elim
  exact (he _ hx).trans (he _ hy).symm

private abbrev Tag (n : ℕ) := Fin n × Fin 3

-- Charge a marker for its own darts and the rail darts at its sampled full site.
private def Reserved (G : SimpleGraph (Fin m)) (c : Sym2 (Fin m) → ℕ)
    (r : Tag n → Fin m) (p : Tag n) (d : G.Dart) : Prop :=
  c d.edge = mark p.1 p.2 ∨ (d.fst = r p ∧ Full G c d.fst p.1 p.2 ∧
    (c d.edge = rail p.1 ∨ c d.edge = rail (p.1.val + 1)))

open Classical in
private theorem reserve_unique {r : Tag n → Fin m} (hd : ∀ v, G.degree v ≤ 3)
    {p q : Tag n} {d : G.Dart} (hp : Reserved G c r p d) (hq : Reserved G c r q d) : p = q := by
  have he : (p.1.val = q.1.val ∧ p.2 = q.2) → p = q :=
    fun h => Prod.ext (Fin.ext h.1) h.2
  rcases hp with hp | ⟨-, fp, hp⟩ <;> rcases hq with hq | ⟨-, fq, hq⟩
  · exact he (mark_inj (hp.symm.trans hq))
  · rcases hq with hq | hq <;> exact (rail_ne_mark _ _ _ (hq.symm.trans hp)).elim
  · rcases hp with hp | hp <;> exact (rail_ne_mark _ _ _ (hp.symm.trans hq)).elim
  · obtain ⟨_, _, _, -, -, hs⟩ := fp
    exact he (fq.label hd hs)

private def Sample (G : SimpleGraph (Fin m)) (c : Sym2 (Fin m) → ℕ) (v : Fin m)
    (p : Tag n) := (∃ a, Step G c v (rail p.1) a) ∧
      ∃ b, Trace G c v (cell p.1 (some p.2)) b

-- A folded detour saturates its site. An unfolded one already uses four marker darts.
open Classical in
private theorem reserve_four (r : Tag n → Fin m) (p : Tag n) (h : Sample G c (r p) p) :
    4 ≤ (Finset.univ.filter (Reserved G c r p)).card := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  obtain ⟨x, y, hx, hy, ht⟩ := trace_cell.mp hb
  let u : G.Dart := ⟨(r p, x), hx.1⟩
  let w : G.Dart := ⟨(y, x), hy.1⟩
  have hu : c u.edge = mark p.1 p.2 := hx.2
  have hu' : c u.symm.edge = mark p.1 p.2 := hx.rev.2
  have four (s t : G.Dart) (hs : Reserved G c r p s) (ht : Reserved G c r p t)
      (h₁ : s ≠ u) (h₂ : s ≠ u.symm) (h₃ : t ≠ u) (h₄ : t ≠ u.symm) (h₅ : s ≠ t) :
      4 ≤ (Finset.univ.filter (Reserved G c r p)).card := by
    have hm : ({s, t, u.symm, u} : Finset G.Dart) ⊆ Finset.univ.filter (Reserved G c r p) := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hs, ht, Or.inl hu', Or.inl hu⟩
    simpa [h₁, h₂, h₃, h₄, h₅, u.symm_ne] using Finset.card_le_card hm
  by_cases hxy : y = r p
  · subst y
    let s : G.Dart := ⟨(r p, a), ha.1⟩
    let t : G.Dart := ⟨(r p, b), ht.1⟩
    have hf : Full G c (r p) p.1 p.2 := ⟨a, b, x, ha, ht, hx⟩
    have hs : c s.edge = rail p.1 := ha.2
    have ht' : c t.edge = rail (p.1.val + 1) := ht.2
    refine four s t (.inr ⟨rfl, hf, .inl hs⟩) (.inr ⟨rfl, hf, .inr ht'⟩) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro he
      have hh := congrArg (fun d : G.Dart => c d.edge) he
      simp only [hs, ht', hu, hu'] at hh
      unfold rail at hh
      try unfold mark at hh
      omega
  · refine four w w.symm (.inl hy.2) (.inl hy.rev.2) ?_ ?_ ?_ ?_ w.symm_ne.symm
    · exact fun h => hxy (congrArg (fun d : G.Dart => d.fst) h)
    · exact fun h => hy.1.ne (congrArg (fun d : G.Dart => d.fst) h)
    · exact fun h => hx.1.ne (congrArg (fun d : G.Dart => d.fst) h.symm)
    · exact fun h => hxy (congrArg (fun d : G.Dart => d.snd) h)

open Classical in
private theorem few_free (r : Tag n → Fin m) (hr : ∀ p, Sample G c (r p) p)
    (hd : ∀ v, G.degree v ≤ 3) (he : G.edgeSet.ncard ≤ 6 * n + 3) :
    ∃ free : Finset G.Dart, free.card ≤ 6 ∧ ∀ d ∉ free, ∃ p, Reserved G c r p d := by
  let t (p : Tag n) := Finset.univ.filter (Reserved G c r p)
  let s := Finset.univ.biUnion t
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Tag n))) t := by
    intro p _ q _ hn
    exact Finset.disjoint_left.mpr fun d h g => hn
      (reserve_unique hd (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2)
  have hs : 12 * n ≤ s.card := by
    unfold s
    rw [Finset.card_biUnion hdis]
    have h := Finset.sum_le_sum (s := Finset.univ) fun p _ => reserve_four r p (hr p)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at h
    exact le_trans (by omega) h
  refine ⟨sᶜ, ?_, ?_⟩
  · have heg : G.edgeFinset.card ≤ 6 * n + 3 := by
      rwa [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
    rw [Finset.card_compl, SimpleGraph.dart_card_eq_twice_card_edges]
    omega
  · intro d h
    simp only [Finset.mem_compl, not_not, s, Finset.mem_biUnion, Finset.mem_univ, true_and,
      t, Finset.mem_filter] at h
    exact h

private def Covered (G : SimpleGraph (Fin m)) (c : Sym2 (Fin m) → ℕ)
    (r : Tag n → Fin m) (i : ℕ) :=
  ∀ v z, Step G c v (rail i) z → ∃ p, v = r p ∧ Full G c v p.1 p.2

-- The seven even-numbered copies have disjoint rail intervals, including both endpoints.
open Classical in
private theorem clean_window {w : ℕ} (hw : 0 < w) (r : Tag n → Fin m)
    (hr : ∀ p, Sample G c (r p) p) (hd : ∀ v, G.degree v ≤ 3)
    (he : G.edgeSet.ncard ≤ 6 * n + 3) :
    ∃ t < 13, ∀ i, t * w ≤ i → i ≤ t * w + w → Covered G c r i := by
  obtain ⟨s, hs, hc⟩ := few_free r hr hd he
  by_contra! h
  have bad (t : Fin 7) : ∃ d ∈ s, ∃ i, 2 * t.val * w ≤ i ∧ i ≤ 2 * t.val * w + w ∧
      c d.edge = rail i := by
    obtain ⟨i, h₁, h₂, hi⟩ := h (2 * t.val) (by omega)
    unfold Covered at hi
    push Not at hi
    obtain ⟨v, z, hz, hnot⟩ := hi
    let d : G.Dart := ⟨(v, z), hz.1⟩
    refine ⟨d, ?_, i, h₁, h₂, hz.2⟩
    by_contra he'
    obtain ⟨p, hp⟩ := hc d he'
    rcases hp with h | ⟨e, f, -⟩
    · exact rail_ne_mark _ _ _ (hz.2.symm.trans h)
    · exact hnot p e f
  choose d hd' i hl hu hi using bad
  have sep (a b : Fin 7) (hab : a < b) : i a < i b := by
    have hmul := Nat.mul_le_mul_right w (show 2 * a.val + 2 ≤ 2 * b.val by omega)
    rw [Nat.add_mul] at hmul
    have := hu a
    have := hl b
    omega
  have hinj : Function.Injective d := by
    intro a b h
    have eq := (hi a).symm.trans ((congrArg (fun d : G.Dart => c d.edge) h).trans (hi b))
    unfold rail at eq
    rcases lt_trichotomy a b with hh | hh | hh
    · have := sep a b hh; omega
    · exact hh
    · have := sep b a hh; omega
  have hc' := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) d
    (fun t _ => hd' t) hinj.injOn
  simp only [Finset.card_univ, Fintype.card_fin] at hc'
  omega

open Classical in
private theorem Full.rail_index (hd : ∀ v, G.degree v ≤ 3) (h : Full G c v j k)
    (hx : Step G c v (rail i) x) : i = j ∨ i = j + 1 := by
  obtain ⟨_, ht⟩ := h.only hd
  rcases ht _ _ hx with h | ⟨h, -⟩ | h
  · unfold rail at h; omega
  · unfold rail at h; omega
  · exact (rail_ne_mark _ _ _ h).elim

-- Both ends of a marked detour must be the sampled site for the same marker.
open Classical in
private theorem at_site {r : Tag n → Fin m} {q : Query} {a : ℕ → Fin m}
    (hd : ∀ v, G.degree v ≤ 3) (ha : Track G c n q a) (hi : i < n)
    (h₀ : Covered G c r i) (h₁ : Covered G c r (i + 1)) :
    ∃ k, a i = r (⟨i, hi⟩, k) ∧ Full G c (a i) i k ∧
      Step G c (a i) (rail (i + 1)) (a (i + 1)) ∧ (∀ l, q i = some l → l = k) := by
  obtain ⟨z, hz⟩ := ha.1 i hi.le
  obtain ⟨p, hp, hf⟩ := h₀ _ _ hz
  have ht := ha.2 i hi
  cases hq : q i with
  | none =>
    simp only [hq, cell, Trace, exists_eq_right] at ht
    have e : i = p.1.val := by
      have := hf.rail_index hd hz
      have := hf.rail_index hd ht
      omega
    refine ⟨p.2, ?_, e.symm ▸ hf, ht, by simp⟩
    exact hp.trans (congrArg r (Prod.ext (Fin.ext e.symm) rfl))
  | some l =>
    rw [hq] at ht
    obtain ⟨x, y, hx, hy, hout⟩ := trace_cell.mp ht
    obtain ⟨p', hp', hf'⟩ := h₁ _ _ hout
    obtain ⟨e, f⟩ := hf.label hd hx
    obtain ⟨e', f'⟩ := hf'.label hd hy
    have ep : p = (⟨i, hi⟩, l) := Prod.ext (Fin.ext e.symm) f.symm
    have ep' : p' = (⟨i, hi⟩, l) := Prod.ext (Fin.ext e'.symm) f'.symm
    subst p p'
    have ey := hp'.trans hp.symm
    rw [ey] at hout
    exact ⟨l, hp, hf, hout, by simp⟩

open Classical in
private theorem window_coloring {es : List Edge} {e : ℕ → Edge} {r : Tag n → Fin m} {b : ℕ}
    (hb : b + es.length ≤ n) (hw : 0 < es.length)
    (he : ∀ i, (hi : i < es.length) → e (b + i) = es[i])
    (hne : ∀ p ∈ es, p.1 ≠ p.2) (hd : ∀ v, G.degree v ≤ 3)
    (hc : ∀ i, b ≤ i → i ≤ b + es.length → Covered G c r i)
    (ht : ∀ q ∈ queries n e, ∃ a, Track G c n q a) : ∃ f, ColProper f es := by
  let used (v : ℕ) := ask e v ∈ queries n e
  have ha (v : Subtype used) : ∃ a, Track G c n (ask e v) a := ht _ v.property
  choose a htrack using ha
  have loc (v : Subtype used) (i : ℕ) (hi : i < es.length) :=
    at_site hd (htrack v) (show b + i < n by omega) (hc _ (by omega) (by omega))
      (hc _ (by omega) (by omega))
  choose k hk using loc
  let f (v : ℕ) := if h : used v then k ⟨v, h⟩ 0 hw else 0
  have same (v w : Subtype used) (h : f v = f w) (i : ℕ) (hi : i < es.length) :
      a v (b + i) = a w (b + i) := by
    induction i with
    | zero =>
      simp only [f, dite_eq_left v.property, dite_eq_left w.property] at h
      rw [(hk v 0 hw).1, (hk w 0 hw).1, h]
    | succ i ih =>
      have hi' : i < es.length := by omega
      have h₁ := hk v i hi'
      have h₂ := (hk w i hi').2.2.1
      rw [← ih hi'] at h₂
      exact h₁.2.1.exit hd h₁.2.2.1 h₂
  refine ⟨f, fun p hp h => ?_⟩
  obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp
  have ee := (he i hi).trans hip
  have hn : b + i ∈ List.range n := List.mem_range.mpr (by omega)
  have hu : used p.1 := List.mem_flatMap.mpr ⟨b + i, hn, by simp [ee]⟩
  have hv : used p.2 := List.mem_flatMap.mpr ⟨b + i, hn, by simp [ee]⟩
  let u : Subtype used := ⟨p.1, hu⟩
  let v : Subtype used := ⟨p.2, hv⟩
  have h₁ := hk u i hi
  have h₂ := hk v i hi
  have hzero := h₁.2.2.2 0 (by simp [ask, ee, u])
  have hone := h₂.2.2.2 1 (by simp [ask, ee, v, (hne p hp).symm])
  obtain ⟨_, _, _, -, -, hy⟩ := h₂.2.1
  rw [← same u v h i hi] at hy
  have := (h₁.2.1.label hd hy).2
  omega

end Counting

private theorem to_coloring {es : List Edge} {e : ℕ → Edge}
    (he : ∀ t < 13, ∀ i, (hi : i < es.length) → e (t * es.length + i) = es[i])
    (hne : ∀ p ∈ es, p.1 ≠ p.2)
    (h : GraphInferenceFeasible (instanceOf (13 * es.length) e)) :
    ∃ f, ColProper f es := by
  by_cases hw : 0 < es.length
  · obtain ⟨m, G, c, -, hd, hb, u, v, w, -, htrace⟩ := h
    let n := 13 * es.length
    have ht (q : Query) (hq : q ∈ queries n e) : ∃ a, Track G c n q a := by
      obtain ⟨x, y, hy⟩ := trace_at (trace_walk.mpr ⟨w, htrace⟩) hq
      obtain ⟨a, ha, -⟩ := trace_track hy
      exact ⟨a, ha⟩
    have hs (p : Tag n) : ∃ x, Sample G c x p := by
      obtain ⟨a, ha⟩ := ht (probe p.1 p.2) (List.mem_flatMap.mpr
        ⟨p.1, List.mem_range.mpr p.1.isLt, by
          have hk : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
          rcases hk with h | h | h <;> simp [h]⟩)
      refine ⟨a p.1, ha.1 _ p.1.isLt.le, a (p.1.val + 1), ?_⟩
      simpa [probe] using ha.2 _ p.1.isLt
    choose r hr using hs
    obtain ⟨t, hlt, hc⟩ := clean_window hw r hr hd hb
    apply window_coloring (n := n) _ hw (he t hlt) hne hd hc ht
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hlt
  · have : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨fun _ => 0, by simp [this, ColProper]⟩

private def readEdge (s : Bits) (i : ℕ) : Edge :=
  let b := frameAt (bitEncode i) s
  (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def output (s : Bits) :=
  bitEncode (instanceOf (FrameMap.frameMarks s).length (readEdge s))

private def copies (s : Bits) := (List.replicate 13 s).flatten

private def transform (x : Bits) :=
  output (copies (firstFrame (afterFrame (convF x))))

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def block (b : Bool) (i : ℕ) :=
  if b then (delimit (bitEncode i)).reverse else delimit (bitEncode i)

-- Reversing the bits of each frame separately allows a final bit reversal to reverse the list.
private def Fast (w : Bits → List ℕ) :=
  ∀ b, IsPolyTime fun s => (w s).flatMap (block b)

private theorem Fast.append {v w : Bits → List ℕ} (hv : Fast v) (hw : Fast w) :
    Fast fun s => v s ++ w s := by
  intro b
  simp only [List.flatMap_append]
  exact polyAppend (hv b) (hw b)

private theorem Fast.one {i : Bits → ℕ} (hi : PolyCount i) : Fast fun s => [i s] := by
  intro b
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases b
  · exact hi.binary.comp polyDelimit
  · exact (hi.binary.comp polyDelimit).comp BinaryNatArith.isPolyTime_reverse

private theorem Fast.branch {p : Bits → Prop} [DecidablePred p] {v w : Bits → List ℕ}
    (hp : IsPolyTime fun x => decide (p x)) (hv : Fast v) (hw : Fast w) :
    Fast fun x => if p x then v x else w x := by
  intro b
  convert polyIte hp (hv b) (hw b) using 2 with s
  simp only [decide_eq_true_eq]
  split <;> rfl

private theorem Fast.loop {n : Bits → ℕ} {w : Bits → ℕ → List ℕ}
    (hn : PolyCount n) (hw : Fast fun s => w (afterFrame s) (firstFrame s).length) :
    Fast fun s => (List.range (n s)).flatMap (w s) := by
  intro b
  simp only [List.flatMap_assoc]
  exact polyFlatMapRange (f := fun s i => (w s i).flatMap (block b)) hn (hw b)

private theorem Fast.trip {n : Bits → ℕ} {q : Bits → Query}
    (hn : PolyCount n) (hq : Fast fun s =>
      cell (firstFrame s).length (q (afterFrame s) (firstFrame s).length)) :
    Fast fun s => trip (n s) (q s) := by
  have h : Fast fun s => outward (n s) (q s) :=
    (Fast.one (PolyCount.const (rail 0))).append
      (Fast.loop (w := fun s i => cell i (q s i)) hn hq)
  refine h.append fun b => ?_
  convert (h (!b)).comp BinaryNatArith.isPolyTime_reverse using 2 with s
  simp only [Function.comp_apply, List.reverse_flatMap]
  cases b <;> simp [block, Function.comp_def] <;> rfl

private theorem fastCell (k : Option (Fin 3)) : Fast fun s => cell (firstFrame s).length k := by
  have hi := PolyCount.length polyFirstFrame
  have hr := Fast.one ((PolyCount.const 4).mul (hi.add (PolyCount.const 1)))
  cases k with
  | none => exact hr
  | some j =>
    have hm := Fast.one ((((PolyCount.const 4).mul hi).add (PolyCount.const j.val)).add
      (PolyCount.const 1))
    exact hm.append (hm.append hr)

private theorem polyField {s : Bits → Bits} {i : Bits → ℕ} (hs : IsPolyTime s)
    (hi : PolyCount i) : IsPolyTime fun x => frameAt (bitEncode (i x)) (s x) :=
  polyFrameAt hi.binary hs

private theorem fastAsk {n : Bits → ℕ} {s v : Bits → Bits} (hn : PolyCount n)
    (hs : IsPolyTime s) (hv : IsPolyTime v) :
    Fast fun x => trip (n x) (ask (readEdge (s x)) (decodeNat (v x))) := by
  apply Fast.trip hn
  have h := polyField (polyAfterFrame.comp hs) (PolyCount.length polyFirstFrame)
  have ht := polyAfterFrame.comp hv
  simp only [ask, apply_ite (cell _)]
  exact Fast.branch (polyNatEq ht (h.comp polyFirstFrame)) (fastCell (some 0))
    (Fast.branch (polyNatEq ht (h.comp polyAfterFrame)) (fastCell (some 1)) (fastCell none))

private theorem polyOutput : IsPolyTime output := by
  have hm : IsPolyTime FrameMap.frameMarks := polyScan _ _ _
  have hn := PolyCount.length hm
  have hn' := PolyCount.length (polyAfterFrame.comp hm)
  have hp (k : Fin 3) : Fast fun s => trip (FrameMap.frameMarks (afterFrame s)).length
      (probe (firstFrame s).length k) := by
    apply Fast.trip hn'
    simp only [probe, apply_ite (cell _)]
    exact Fast.branch ((PolyCount.length polyFirstFrame).eq
      (PolyCount.length (polyAfterFrame.comp polyFirstFrame))) (fastCell (some k)) (fastCell none)
  have he := polyField polyAfterFrame (PolyCount.length polyFirstFrame)
  have ha := fastAsk hn' polyAfterFrame (he.comp polyFirstFrame)
  have hb := fastAsk hn' polyAfterFrame (he.comp polyAfterFrame)
  have hw : Fast fun s => (instanceOf (FrameMap.frameMarks s).length (readEdge s)).1 := by
    simp only [instanceOf, queries, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    apply Fast.loop hn
    exact (hp 0).append ((hp 1).append ((hp 2).append (ha.append hb)))
  have hw' : IsPolyTime fun s => bitEncode (instanceOf (FrameMap.frameMarks s).length
      (readEdge s)).1 := by
    simp only [bitEncode_eq_flatMap]
    exact hw false
  exact polyPack hw' (((PolyCount.const 6).mul hn).add (PolyCount.const 3)).binary

private theorem polyTransform : IsPolyTime transform := by
  have hc (k : ℕ) : IsPolyTime fun s : Bits => (List.replicate k s).flatten := by
    induction k with
    | zero => exact polyConst []
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      exact polyAppend (polyDecode polyEncode) ih
  exact (((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame).comp (hc 13)).comp
    polyOutput

private def repeated (k : ℕ) (es : List Edge) := (List.replicate k es).flatten

private theorem repeated_length (es : List Edge) (k : ℕ) :
    (repeated k es).length = k * es.length := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => simp [repeated, List.replicate_succ, Nat.succ_mul, Nat.add_comm] at ih ⊢

private theorem repeated_at (es : List Edge) (k t i : ℕ) (ht : t < k) (hi : i < es.length)
    (hb : t * es.length + i < (repeated k es).length) :
    (repeated k es)[t * es.length + i] = es[i] := by
  have h : repeated k es = repeated t es ++ (es ++ repeated (k - t - 1) es) := by
    calc
      _ = repeated (t + (k - t - 1 + 1)) es := by congr 1; omega
      _ = _ := by rw [repeated, List.replicate_add, List.flatten_append, List.replicate_succ,
        List.flatten_cons]; rfl
  simp only [h, List.getElem_append_right (show (repeated t es).length ≤ t * es.length + i by
    rw [repeated_length]; omega), repeated_length, Nat.add_sub_cancel_left]
  exact List.getElem_append_left hi

private theorem readEdge_encode (es : List Edge) {i : ℕ} (hi : i < es.length) :
    readEdge (bitEncode es) i = es[i] := by
  have he := frameAt_decode (bitDecode_bitEncode es) (j := bitEncode i)
    (by simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using hi)
  simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] at he
  obtain ⟨ha, hb⟩ := decode_pair_fields (a := es[i].1) (b := es[i].2) he
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem output_correct {es : List Edge} (hne : ∀ p ∈ es, p.1 ≠ p.2) :
    graphInferenceDegreeThreeTreesDec (output (copies (bitEncode es))) = true ↔
      ∃ f, ColProper f es := by
  have enc (k : ℕ) : (List.replicate k (bitEncode es)).flatten = bitEncode (repeated k es) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih]
      exact (bitEncode_append es (repeated k es)).symm.trans
        (by simp [repeated, List.replicate_succ])
  have cnt (l : List Edge) : (FrameMap.frameMarks (bitEncode l)).length = l.length := by
    change (FrameMap.frameMarks ((l.map bitEncode).map delimit).flatten).length = _
    rw [FrameMap.frameMarks_frames, List.length_replicate, List.length_map]
  rw [copies, enc, output, cnt, repeated_length]
  simp only [graphInferenceDegreeThreeTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun h => to_coloring ?_ hne h.2, ?_⟩
  · intro t ht i hi
    have hb : t * es.length + i < (repeated 13 es).length := by
      rw [repeated_length]
      exact lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht)
    rw [readEdge_encode _ hb, repeated_at es 13 t i ht hi hb]
  · rintro ⟨f, hf⟩
    refine ⟨by simp [WellFormed, instanceOf], of_coloring f ?_⟩
    intro i hi
    have hb : i < (repeated 13 es).length := by rwa [repeated_length]
    rw [readEdge_encode _ hb]
    apply hf
    obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp (List.getElem_mem hb)
    rwa [(List.mem_replicate.mp hl).2] at hm

private theorem transform_correct {n : ℕ} {es : List Edge}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    col3Dec (encodeE n es) = graphInferenceDegreeThreeTreesDec (transform (encodeE n es)) := by
  have hr : ∀ p ∈ es, p.1 < n ∧ p.2 < n := fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩
  have hg := (gad_good n es n le_rfl hr).2
  have hs : ∀ p ∈ gad n es, p.1 < n + 3 * es.length ∧ p.2 < n + 3 * es.length ∧ p.1 ≠ p.2 :=
    fun p hp => ⟨(hg p hp).2.1, (hg p hp).2.2.1, (hg p hp).2.2.2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, ← colorable_target_iff hb,
    transform, convF_encodeE]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ graphInferenceDegreeThreeTreesDec
    (output (copies (firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ))))))) = true
  rw [afterFrame_delimit, firstFrame_delimit, colorable_iff_exists_colProper hs,
    output_correct fun p hp => (hs p hp).2.2]

/-- **SAT reduces to GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Maruyama and Miyano (1995), Theorem 1; Crescenzi and Kann,
MINIMUM GRAPH INFERENCE. -/
public theorem satDec_polyManyOneRed_graphInferenceDegreeThreeTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphInferenceDegreeThreeTreesDec := by
  refine ⟨transform ∘ reduceCol, isPolyTime_reduceCol.comp polyTransform, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, transform_correct hb]

end MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees
