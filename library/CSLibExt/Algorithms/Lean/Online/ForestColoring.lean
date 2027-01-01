/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD

/-!
# Online coloring of forests needs logarithmically many colors, and First-Fit uses no more

**Question.** The vertices of a graph arrive one at a time, each with its edges to the vertices
that arrived before, and each must receive a color at once, different from the colors of those
earlier neighbours. How many colors can such an online rule be forced to use on a forest?

**Model.** An arrival list $G$ gives, for the $a$-th vertex, the set of its earlier neighbours;
the graph is a forest when it has no cycle. A deterministic online coloring rule sees, for each
earlier vertex, its edges to earlier vertices and the color it gave it, then the edges of the new
vertex to earlier vertices, and returns the color of the new vertex, a natural number. It is
proper when it never gives a vertex the color of an earlier neighbour. First-Fit gives the least
color that no earlier neighbour has.

* `IsArrival`, `graph`, `Rule`, `Rule.IsProper`, `history`, `colors`, `firstFit`: the model.
* `firstFit_isProper`: First-Fit is proper.
* `exists_le_card_colors`: for every proper deterministic online coloring rule and every
  $k \ge 1$, some forest with $2^{k-1}$ vertices and an order of arrival make the rule use at least
  $k$ colors.
* `colors_firstFit_le`, `card_colors_firstFit_le`: on every forest with $n$ vertices, in every
  order of arrival, First-Fit gives colors at most $\lfloor \log_2 n \rfloor$, so it uses at most
  $\lfloor \log_2 n \rfloor + 1$ colors.

**Reading.** On forests with $n = 2^{k-1}$ vertices the two bounds meet: every proper
deterministic online rule can be forced to use $\log_2 n + 1$ colors, and First-Fit never uses
more.

## References

* A. Gyárfás and J. Lehel, *On-line and first fit colorings of graphs*, Journal of Graph Theory 12
  (1988), 217–227.
* D. R. Bean, *Effective coloration*, Journal of Symbolic Logic 41 (1976), 469–480.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.ForestColoring

open Finset

/-! ### The model -/

/-- **Arrival list.** A list $G$ of finite sets of natural numbers is an arrival list when every
element of its $a$-th set is smaller than $a$: the $a$-th vertex arrives with the set $G_a$ of its
earlier neighbours.

Source: introduced here. -/
def IsArrival (G : List (Finset ℕ)) : Prop :=
  ∀ a (ha : a < G.length), ∀ b ∈ G[a], b < a

/-- **Graph of an arrival list.** For an arrival list $G$, the simple graph on the natural numbers
with an edge between $a$ and $b$ when one of them is an earlier neighbour of the other; vertices
from the length of $G$ on are isolated. The graph is a forest when it is acyclic.

Source: introduced here. -/
def graph (G : List (Finset ℕ)) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun a b => b ∈ G.getD a ∅

/-- **Deterministic online coloring rule.** A rule receives, for each earlier vertex, its set of
earlier neighbours and the color it gave it, then the set of earlier neighbours of the new vertex;
the number it returns is the color of the new vertex. The results ask the rule to be proper on
every input; this loses nothing on forests, since a rule proper on forests can be changed to
First-Fit on the other inputs without changing what it does on forests.

Source: introduced here. -/
abbrev Rule := List (Finset ℕ × ℕ) → Finset ℕ → ℕ

/-- **Proper rule.** A rule is proper when it never gives a new vertex the color of one of its
earlier neighbours.

Source: introduced here. -/
def Rule.IsProper (ρ : Rule) : Prop :=
  ∀ h s, ∀ b ∈ s, ∀ hb : b < h.length, ρ h s ≠ h[b].2

/-- **Run of a rule.** For a rule $\rho$ and an arrival list $G$, the list of pairs formed by the
set of earlier neighbours of each vertex and the color that $\rho$ gives it, the vertices arriving
in the order of $G$.

Source: introduced here. -/
def history (ρ : Rule) (G : List (Finset ℕ)) : List (Finset ℕ × ℕ) :=
  G.foldl (fun h s => h ++ [(s, ρ h s)]) []

/-- **Colors of a run.** For a rule $\rho$ and an arrival list $G$, the list of the colors that
$\rho$ gives to the vertices of $G$.

Source: introduced here. -/
def colors (ρ : Rule) (G : List (Finset ℕ)) : List ℕ :=
  (history ρ G).map Prod.snd

/-- **Colors of the earlier neighbours.** For the run $h$ so far and the set $s$ of earlier
neighbours of a new vertex, the set of colors of the elements of $s$ that are earlier vertices.

Source: introduced here. -/
def usedColors (h : List (Finset ℕ × ℕ)) (s : Finset ℕ) : Finset ℕ :=
  (s.filter (· < h.length)).image fun b => (h.getD b (∅, 0)).2

/-- **First-Fit.** The rule that gives a new vertex the least color that no earlier neighbour has.

Source: A. Gyárfás and J. Lehel, *On-line and first fit colorings of graphs*, Journal of Graph
Theory 12 (1988). -/
noncomputable def firstFit : Rule := fun h s =>
  Nat.find (Infinite.exists_notMem_finset (usedColors h s))

/-! ### Runs -/

-- One more vertex adds one pair at the end of the run.
private theorem history_append_singleton (ρ : Rule) (G : List (Finset ℕ)) (s : Finset ℕ) :
    history ρ (G ++ [s]) = history ρ G ++ [(s, ρ (history ρ G) s)] := by
  simp [history, List.foldl_append]

-- The run has one pair for each vertex.
private theorem length_history (ρ : Rule) (G : List (Finset ℕ)) :
    (history ρ G).length = G.length := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G s ih => simp [history_append_singleton, ih]

-- The run of a longer arrival list extends the run of a shorter one.
private theorem history_append (ρ : Rule) (G E : List (Finset ℕ)) :
    ∃ t, history ρ (G ++ E) = history ρ G ++ t := by
  induction E using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton E s ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [(s, ρ (history ρ (G ++ E)) s)], ?_⟩
    rw [← List.append_assoc, history_append_singleton, ht, List.append_assoc]

-- The color of a vertex, read from the colors of the run.
private abbrev col (ρ : Rule) (G : List (Finset ℕ)) (x : ℕ) : ℕ := (colors ρ G).getD x 0

-- The run has one color for each vertex.
private theorem length_colors (ρ : Rule) (G : List (Finset ℕ)) :
    (colors ρ G).length = G.length := by
  simp [colors, length_history]

-- The color of an earlier vertex does not depend on the later vertices.
private theorem col_append (ρ : Rule) (G E : List (Finset ℕ)) {x : ℕ} (hx : x < G.length) :
    col ρ (G ++ E) x = col ρ G x := by
  obtain ⟨t, ht⟩ := history_append ρ G E
  simp only [col, colors, ht, List.map_append]
  rw [List.getD_append _ _ _ _ (by simpa [length_history] using hx)]

-- The new vertex gets the color that the rule chooses from the run so far.
private theorem col_snoc (ρ : Rule) (G : List (Finset ℕ)) (s : Finset ℕ) :
    col ρ (G ++ [s]) G.length = ρ (history ρ G) s := by
  simp [col, colors, history_append_singleton, length_history]

-- The run so far records the colors of the earlier vertices.
private theorem history_getElem_snd (ρ : Rule) (G : List (Finset ℕ)) {b : ℕ}
    (hb : b < (history ρ G).length) : (history ρ G)[b].2 = col ρ G b := by
  simp [col, colors, hb]

-- The color of a vertex is the rule's choice from the run of the earlier vertices.
private theorem col_eq (ρ : Rule) {G : List (Finset ℕ)} {v : ℕ} (hv : v < G.length) :
    col ρ G v = ρ (history ρ (G.take v)) G[v] := by
  have hG : G = (G.take v ++ [G[v]]) ++ G.drop (v + 1) := by
    simp [List.take_append_drop]
  have hlen : (G.take v).length = v := by simp [hv.le]
  have h1 := col_append ρ (G.take v ++ [G[v]]) (G.drop (v + 1)) (x := v) (by simp [hv])
  rw [← hG] at h1
  have h2 := col_snoc ρ (G.take v) G[v]
  rw [hlen] at h2
  rw [h1, h2]

-- A proper rule gives a new vertex a color that no earlier neighbour has.
private theorem col_ne (ρ : Rule) (hρ : ρ.IsProper) (G : List (Finset ℕ)) (s : Finset ℕ)
    {b : ℕ} (hb : b ∈ s) (hbG : b < G.length) : col ρ (G ++ [s]) G.length ≠ col ρ G b := by
  rw [col_snoc, ← history_getElem_snd ρ G (by rwa [length_history])]
  exact hρ _ s b hb _

-- The color of an earlier vertex, read from the run so far.
private theorem history_take_getD (ρ : Rule) {G : List (Finset ℕ)} {v b : ℕ} (hv : v ≤ G.length)
    (hb : b < v) : ((history ρ (G.take v)).getD b (∅, 0)).2 = col ρ G b := by
  have hlen : (history ρ (G.take v)).length = v := by simp [length_history, hv]
  rw [List.getD_eq_getElem _ _ (by omega), history_getElem_snd, ← col_append ρ (G.take v)
    (G.drop v) (by simp; omega), List.take_append_drop]

/-! ### Links through earlier vertices -/

-- With an arrival list, an earlier neighbour is earlier, and the vertex is in the list.
private theorem lt_of_mem {G : List (Finset ℕ)} (hG : IsArrival G) {a b : ℕ}
    (h : b ∈ G.getD a ∅) : b < a ∧ a < G.length := by
  by_cases ha : a < G.length
  · rw [List.getD_eq_getElem _ _ ha] at h
    exact ⟨hG a ha b h, ha⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h
    simp at h

-- An earlier neighbour is adjacent.
private theorem adj_of_mem {G : List (Finset ℕ)} (hG : IsArrival G) {a b : ℕ}
    (h : b ∈ G.getD a ∅) : (graph G).Adj a b :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨(lt_of_mem hG h).1.ne', Or.inl h⟩

-- With an arrival list, a vertex adjacent to a later vertex is one of its earlier neighbours.
private theorem mem_of_adj {G : List (Finset ℕ)} (hG : IsArrival G) {a b : ℕ}
    (h : (graph G).Adj a b) (hba : b < a) : b ∈ G.getD a ∅ := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
  · exact h
  · exact absurd (lt_of_mem hG h).1 (by omega)

-- Two vertices below `v` joined by an edge.
private def Link (G : List (Finset ℕ)) (v x y : ℕ) : Prop :=
  x < v ∧ y < v ∧ (graph G).Adj x y

-- Two vertices joined by a walk through vertices below `v`.
private def Linked (G : List (Finset ℕ)) (v : ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (Link G v)

-- A link below `v` is a link below every larger bound.
private theorem Linked.mono {G : List (Finset ℕ)} {v w x y : ℕ} (h : Linked G v x y)
    (hvw : v ≤ w) : Linked G w x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1.trans_le hvw, hbc.2.1.trans_le hvw, hbc.2.2⟩

-- Links go both ways.
private theorem Linked.symm {G : List (Finset ℕ)} {v x y : ℕ} (h : Linked G v x y) :
    Linked G v y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

-- Links below `v` do not depend on the vertices from `v` on.
private theorem linked_append {G E : List (Finset ℕ)} {v : ℕ} (hv : v ≤ G.length) :
    Linked (G ++ E) v = Linked G v := by
  unfold Linked
  congr 1
  funext a b
  apply propext
  unfold Link graph
  simp only [SimpleGraph.fromRel_adj]
  constructor <;> rintro ⟨ha, hb, hab⟩ <;> refine ⟨ha, hb, ?_⟩
  · rwa [List.getD_append _ _ _ _ (ha.trans_le hv), List.getD_append _ _ _ _ (hb.trans_le hv)]
      at hab
  · rwa [List.getD_append _ _ _ _ (ha.trans_le hv), List.getD_append _ _ _ _ (hb.trans_le hv)]

-- A walk through vertices below `v` links its ends.
private theorem linked_of_walk {G : List (Finset ℕ)} {v : ℕ} :
    ∀ {x y : ℕ} (p : (graph G).Walk x y), (∀ z ∈ p.support, z < v) → Linked G v x y
  | _, _, .nil, _ => Relation.ReflTransGen.refl
  | _, _, .cons h p, hp => Relation.ReflTransGen.head
      ⟨hp _ (by simp), hp _ (List.mem_cons_of_mem _ p.start_mem_support), h⟩
      (linked_of_walk p fun z hz => hp z (List.mem_cons_of_mem _ hz))

-- Two vertices below `v` that are linked are joined by a walk through vertices below `v`.
private theorem walk_of_linked {G : List (Finset ℕ)} {v x y : ℕ} (h : Linked G v x y)
    (hx : x < v) : ∃ p : (graph G).Walk x y, ∀ z ∈ p.support, z < v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil, by simpa using hx⟩
  | head hac _ ih =>
    obtain ⟨p, hp⟩ := ih hac.2.1
    refine ⟨.cons hac.2.2 p, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hac.1
    · exact hp z hz

-- An arrival list gives a forest exactly when the earlier neighbours of each vertex are pairwise
-- not linked through earlier vertices.
private theorem isAcyclic_iff {G : List (Finset ℕ)} (hG : IsArrival G) :
    (graph G).IsAcyclic ↔
      ∀ v, ∀ u ∈ G.getD v ∅, ∀ u' ∈ G.getD v ∅, u ≠ u' → ¬ Linked G v u u' := by
  classical
  constructor
  · intro hA v u hu u' hu' hne hL
    obtain ⟨p, hp⟩ := walk_of_linked hL (lt_of_mem hG hu).1
    have hq : ∀ z ∈ p.reverse.bypass.support, z < v := fun z hz =>
      hp z (by simpa using p.reverse.support_bypass_subset_support hz)
    let P₁ : (graph G).Path v u := ⟨.cons (adj_of_mem hG hu') p.reverse.bypass,
      (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨p.reverse.bypass_isPath,
        fun hv => (hq v hv).false⟩⟩
    let P₂ : (graph G).Path v u := ⟨.cons (adj_of_mem hG hu) .nil,
      (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨SimpleGraph.Walk.IsPath.nil,
        by simpa using (lt_of_mem hG hu).1.ne'⟩⟩
    have h := congrArg (fun P : (graph G).Path v u => P.1.length)
      ((SimpleGraph.isAcyclic_iff_subsingleton_path.1 hA v u).elim P₁ P₂)
    simp only [P₁, P₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
    exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (p := p.reverse.bypass) (by omega)).symm
  · intro h w c hc
    set v := c.support.toFinset.max' ⟨w, by simp⟩
    have hv : v ∈ c.support := List.mem_toFinset.1 (max'_mem _ _)
    have hle : ∀ z ∈ (c.rotate v hv).support, z ≤ v := by
      intro z hz
      rcases (SimpleGraph.Walk.mem_support_iff _).1 hz with rfl | hz
      · exact le_rfl
      · exact le_max' _ _ (List.mem_toFinset.2 (List.mem_of_mem_tail
          ((c.support_rotate v hv).mem_iff.1 hz)))
    have hc' := hc.rotate hv
    clear_value v
    generalize c.rotate v hv = c' at hle hc'
    cases c' with
    | nil => exact SimpleGraph.Walk.not_isCycle_nil hc'
    | cons hvu p =>
      rename_i u
      rw [SimpleGraph.Walk.cons_isCycle_iff] at hc'
      have hpr := hc'.1.reverse
      cases hr : p.reverse with
      | nil => exact hvu.ne rfl
      | cons hvu' q =>
        rename_i u'
        rw [hr, SimpleGraph.Walk.cons_isPath_iff] at hpr
        have hsupp : ∀ z ∈ q.support, z ∈ p.support := fun z hz => by
          have : z ∈ p.reverse.support := by rw [hr]; exact List.mem_cons_of_mem _ hz
          simpa using this
        have hlt : ∀ z ∈ q.support, z < v := fun z hz =>
          lt_of_le_of_ne (hle z (List.mem_cons_of_mem _ (hsupp z hz))) fun h => hpr.2 (h ▸ hz)
        have hne : u' ≠ u := by
          rintro rfl
          apply hc'.2
          have : s(v, u') ∈ p.reverse.edges := by rw [hr]; simp
          simpa using this
        exact h v u' (mem_of_adj hG hvu' (hlt u' q.start_mem_support)) u
          (mem_of_adj hG hvu (hlt u q.end_mem_support)) hne (linked_of_walk q hlt)

-- Walks through vertices below `w` cannot leave a final segment `[a, w)` whose vertices have
-- only neighbours in it.
private theorem le_of_linked {G : List (Finset ℕ)} (hG : IsArrival G) {a w x y : ℕ}
    (ha : ∀ z, a ≤ z → ∀ b ∈ G.getD z ∅, a ≤ b) (h : Linked G w x y) (hx : a ≤ x) : a ≤ y := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih =>
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hbc.2.2).2 with h | h
    · exact ha _ ih _ h
    · exact ih.trans (lt_of_mem hG h).1.le

-- Two vertices before such a segment that are linked below `w` are linked before it.
private theorem linked_of_lt {G : List (Finset ℕ)} (hG : IsArrival G) {a w x y : ℕ}
    (ha : ∀ z, a ≤ z → ∀ b ∈ G.getD z ∅, a ≤ b) (h : Linked G w x y) (hx : x < a)
    (hy : y < a) : Linked G a x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hxc hcy ih =>
    rename_i c
    by_cases hc : a ≤ c
    · exact absurd (le_of_linked hG ha hcy hc) (by omega)
    · exact Relation.ReflTransGen.head ⟨hx, by omega, hxc.2.2⟩ (ih (by omega))

-- The sets of earlier neighbours after one more vertex.
private theorem getD_snoc (L : List (Finset ℕ)) (s : Finset ℕ) (y : ℕ) :
    (L ++ [s]).getD y ∅ = if y < L.length then L.getD y ∅ else if y = L.length then s else ∅ := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    exact List.getD_eq_default _ _ (by simp; omega)

-- One more vertex whose earlier neighbours lie in a final segment keeps that segment closed.
private theorem snoc_closed {L : List (Finset ℕ)} {s : Finset ℕ} {a : ℕ} (hL : IsArrival L)
    (ha : ∀ z, a ≤ z → ∀ b ∈ L.getD z ∅, a ≤ b) (hs : ∀ b ∈ s, a ≤ b ∧ b < L.length) :
    IsArrival (L ++ [s]) ∧ ∀ z, a ≤ z → ∀ b ∈ (L ++ [s]).getD z ∅, a ≤ b := by
  refine ⟨fun z hz b hb => ?_, fun z hz b hb => ?_⟩
  · rw [← List.getD_eq_getElem _ ∅ hz, getD_snoc] at hb
    split_ifs at hb with h1 h2
    · exact (lt_of_mem hL hb).1
    · exact h2 ▸ (hs b hb).2
    · simp at hb
  · rw [getD_snoc] at hb
    split_ifs at hb with h1 h2
    · exact ha z hz b hb
    · exact (hs b hb).1
    · simp at hb
/-! ### First-Fit on forests -/

/-- **First-Fit is proper.** First-Fit never gives a new vertex the color of one of its earlier
neighbours.

Source: A. Gyárfás and J. Lehel, *On-line and first fit colorings of graphs*, Journal of Graph
Theory 12 (1988). -/
theorem firstFit_isProper : firstFit.IsProper := by
  intro h s b hb hbl heq
  refine Nat.find_spec (Infinite.exists_notMem_finset (usedColors h s)) ?_
  change firstFit h s ∈ usedColors h s
  rw [heq]
  exact mem_image.2 ⟨b, mem_filter.2 ⟨hb, hbl⟩, by rw [List.getD_eq_getElem _ _ hbl]⟩

-- The colors below `n` add up, as powers of 2, to `2 ^ n - 1`.
private theorem sum_pow_two_add_one (n : ℕ) : ∑ j ∈ range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

-- The vertices up to `v` linked to `v` through vertices up to `v`.
private noncomputable def comp (G : List (Finset ℕ)) (v : ℕ) : Finset ℕ :=
  open Classical in {x ∈ range (v + 1) | Linked G (v + 1) v x}

-- On a forest, a vertex of First-Fit color `c` is linked, through earlier vertices, to at least
-- `2 ^ c` vertices up to it.
private theorem pow_le_card_comp {G : List (Finset ℕ)} (hG : IsArrival G)
    (hF : (graph G).IsAcyclic) (v : ℕ) (hv : v < G.length) :
    2 ^ col firstFit G v ≤ #(comp G v) := by
  classical
  have hfor := (isAcyclic_iff hG).1 hF
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  set c := col firstFit G v
  set N := G.getD v ∅
  have hN : ∀ u ∈ N, u < v := fun u hu => (lt_of_mem hG hu).1
  -- Every smaller color is the color of an earlier neighbour.
  have hcarry : range c ⊆ N.image (col firstFit G) := by
    intro j hj
    have hjc : j < firstFit (history firstFit (G.take v)) G[v] := by
      rw [← col_eq firstFit hv]; exact mem_range.1 hj
    have hmem : j ∈ usedColors (history firstFit (G.take v)) G[v] := by
      by_contra hn
      exact Nat.find_min _ hjc hn
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hmem
    obtain ⟨hbs, hbl⟩ := mem_filter.1 hb
    rw [length_history, List.length_take] at hbl
    refine mem_image.2 ⟨b, ?_, ?_⟩
    · change b ∈ G.getD v ∅
      rw [List.getD_eq_getElem _ _ hv]
      exact hbs
    · rw [history_take_getD _ hv.le (by omega)]
  -- The parts linked to distinct earlier neighbours are disjoint.
  have hdisj : (N : Set ℕ).PairwiseDisjoint (comp G) := by
    intro u hu u' hu' hne
    refine disjoint_left.2 fun x hx hx' => hfor v u hu u' hu' hne ?_
    have h1 := ((mem_filter.1 hx).2).mono (Nat.succ_le_of_lt (hN u hu))
    have h2 := ((mem_filter.1 hx').2).mono (Nat.succ_le_of_lt (hN u' hu'))
    exact h1.trans h2.symm
  have hsub : insert v (N.biUnion (comp G)) ⊆ comp G v := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨self_mem_range_succ _, Relation.ReflTransGen.refl⟩
    obtain ⟨u, hu, hx⟩ := mem_biUnion.1 hx
    obtain ⟨hxr, hxl⟩ := mem_filter.1 hx
    have huv := hN u hu
    refine mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hxr; omega), ?_⟩
    exact Relation.ReflTransGen.head ⟨by omega, by omega, adj_of_mem hG hu⟩
      (hxl.mono (by omega))
  have hvN : v ∉ N.biUnion (comp G) := by
    intro hx
    obtain ⟨u, hu, hx⟩ := mem_biUnion.1 hx
    have := mem_range.1 (mem_filter.1 hx).1
    have := hN u hu
    omega
  calc 2 ^ c = ∑ j ∈ range c, 2 ^ j + 1 := (sum_pow_two_add_one c).symm
    _ ≤ ∑ j ∈ N.image (col firstFit G), 2 ^ j + 1 :=
        Nat.add_le_add_right (sum_le_sum_of_subset hcarry) 1
    _ ≤ ∑ u ∈ N, 2 ^ col firstFit G u + 1 :=
        Nat.add_le_add_right (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _) 1
    _ ≤ ∑ u ∈ N, #(comp G u) + 1 :=
        Nat.add_le_add_right (sum_le_sum fun u hu => ih u (hN u hu) ((hN u hu).trans hv)) 1
    _ = #(insert v (N.biUnion (comp G))) := by
        rw [card_insert_of_notMem hvN, card_biUnion hdisj]
    _ ≤ #(comp G v) := card_le_card hsub

/-- **First-Fit gives colors at most ⌊log₂ n⌋ on every forest with n vertices, in every order of
arrival.** Let $G$ be an arrival list of $n$ vertices whose graph is a forest. Then every color
that First-Fit gives to a vertex of $G$ is at most $\lfloor \log_2 n \rfloor$.

Source: A. Gyárfás and J. Lehel, *On-line and first fit colorings of graphs*, Journal of Graph
Theory 12 (1988), in substance. -/
theorem colors_firstFit_le {G : List (Finset ℕ)} (hG : IsArrival G) (hF : (graph G).IsAcyclic) :
    ∀ c ∈ colors firstFit G, c ≤ Nat.log 2 G.length := by
  classical
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hc
  rw [length_colors] at hv
  refine Nat.le_log_of_pow_le Nat.one_lt_two ?_
  have h := pow_le_card_comp hG hF v hv
  rw [col, List.getD_eq_getElem _ _ (by rwa [length_colors])] at h
  calc 2 ^ (colors firstFit G)[v] ≤ #(comp G v) := h
    _ ≤ #(range (v + 1)) := card_le_card (filter_subset _ _)
    _ ≤ G.length := by simp; omega

/-- **First-Fit uses at most ⌊log₂ n⌋ + 1 colors on every forest with n vertices, in every order
of arrival.** Let $G$ be an arrival list of $n$ vertices whose graph is a forest. Then First-Fit
gives the vertices of $G$ at most $\lfloor \log_2 n \rfloor + 1$ distinct colors.

Source: A. Gyárfás and J. Lehel, *On-line and first fit colorings of graphs*, Journal of Graph
Theory 12 (1988), in substance. -/
theorem card_colors_firstFit_le {G : List (Finset ℕ)} (hG : IsArrival G)
    (hF : (graph G).IsAcyclic) :
    (colors firstFit G).toFinset.card ≤ Nat.log 2 G.length + 1 := by
  calc (colors firstFit G).toFinset.card ≤ #(range (Nat.log 2 G.length + 1)) :=
        card_le_card fun c hc => mem_range.2
          (Nat.lt_succ_of_le (colors_firstFit_le hG hF c (List.mem_toFinset.1 hc)))
    _ = Nat.log 2 G.length + 1 := card_range _

/-! ### The adversary -/

-- Chosen vertices of distinct colors, and one more vertex joined to them, have distinct colors.
private theorem injOn_insert_length (ρ : Rule) (hρ : ρ.IsProper) {L : List (Finset ℕ)}
    {C : Finset ℕ} (hC : ∀ x ∈ C, x < L.length) (hinj : Set.InjOn (col ρ L) C) :
    Set.InjOn (col ρ (L ++ [C])) ↑(insert L.length C) := by
  rw [coe_insert, Set.injOn_insert fun h => (hC _ h).false]
  refine ⟨fun x hx y hy hxy => hinj hx hy ?_, ?_⟩
  · rwa [col_append _ _ _ (hC x hx), col_append _ _ _ (hC y hy)] at hxy
  · rintro ⟨b, hb, hbc⟩
    rw [col_append _ _ _ (hC b hb)] at hbc
    exact col_ne ρ hρ L C hb (hC b hb) hbc.symm

-- A vertex of the block `B` added after `L` whose color is none of the colors of `C`.
private noncomputable def pick (ρ : Rule) (L B : List (Finset ℕ)) (C : Finset ℕ) : ℕ :=
  open Classical in
  if h : ∃ x, L.length ≤ x ∧ x < (L ++ B).length ∧
      col ρ (L ++ B) x ∉ C.image (col ρ (L ++ B)) then h.choose else 0

-- After the list `L`, `force ρ k L` adds `2 ^ k - 1` vertices and chooses `k` of them: the
-- vertices of `force ρ k L` and then of `force ρ k` after them, and a vertex joined to the `k`
-- vertices chosen in the second part; one vertex of that second part, of a color none of the `k`
-- first chosen vertices has, is added to them.
private noncomputable def force (ρ : Rule) : ℕ → List (Finset ℕ) → List (Finset ℕ) × Finset ℕ
  | 0, _ => ([], ∅)
  | k + 1, L =>
    let p := force ρ k L
    let q := force ρ k (L ++ p.1)
    (p.1 ++ (q.1 ++ [q.2]), insert (pick ρ (L ++ p.1) (q.1 ++ [q.2]) p.2) p.2)

-- The invariant of the adversary: the new vertices form a forest attached to nothing earlier,
-- and the chosen vertices have distinct colors and lie in distinct trees.
private def Good (ρ : Rule) (k : ℕ) (L : List (Finset ℕ)) (P : List (Finset ℕ) × Finset ℕ) :
    Prop :=
  P.1.length = 2 ^ k - 1 ∧ IsArrival (L ++ P.1) ∧
    (∀ z, L.length ≤ z → ∀ b ∈ (L ++ P.1).getD z ∅, L.length ≤ b) ∧
    (∀ x ∈ P.2, L.length ≤ x ∧ x < (L ++ P.1).length) ∧ #P.2 = k ∧
    Set.InjOn (col ρ (L ++ P.1)) P.2 ∧
    (∀ z, L.length ≤ z → ∀ u ∈ (L ++ P.1).getD z ∅, ∀ u' ∈ (L ++ P.1).getD z ∅, u ≠ u' →
      ¬ Linked (L ++ P.1) z u u') ∧
    ∀ x ∈ P.2, ∀ x' ∈ P.2, x ≠ x' → ¬ Linked (L ++ P.1) (L ++ P.1).length x x'

-- The adversary keeps its invariant.
private theorem good_force (ρ : Rule) (hρ : ρ.IsProper) :
    ∀ k L, IsArrival L → Good ρ k L (force ρ k L)
  | 0, L, hL => by
    refine ⟨rfl, by simpa [force] using hL, fun z hz b hb => ?_, by simp [force], by simp [force],
      by simp [force], fun z hz u hu => ?_, by simp [force]⟩ <;>
    · rw [force, List.append_nil, List.getD_eq_default _ _ hz] at *
      simp at *
  | k + 1, L, hL => by
    classical
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := good_force ρ hρ k L hL
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := good_force ρ hρ k _ p2
    set p := force ρ k L
    set q := force ρ k (L ++ p.1)
    set Lp := L ++ p.1
    set Lq := Lp ++ q.1
    have hforce : force ρ (k + 1) L =
        (p.1 ++ (q.1 ++ [q.2]), insert (pick ρ Lp (q.1 ++ [q.2]) p.2) p.2) := rfl
    have hLB : Lp ++ (q.1 ++ [q.2]) = Lq ++ [q.2] := by simp [Lq]
    have hL' : L ++ (p.1 ++ (q.1 ++ [q.2])) = Lq ++ [q.2] := by simp [Lq, Lp]
    have hpq : Lp.length ≤ Lq.length := by simp [Lq]
    obtain ⟨hA, hC⟩ := snoc_closed q2 q3 q4
    -- The vertex added to the chosen ones.
    have hex : ∃ x, Lp.length ≤ x ∧ x < (Lp ++ (q.1 ++ [q.2])).length ∧
        col ρ (Lp ++ (q.1 ++ [q.2])) x ∉ p.2.image (col ρ (Lp ++ (q.1 ++ [q.2]))) := by
      rw [hLB]
      have hnot : Lq.length ∉ q.2 := fun h => (q4 _ h).2.false
      have hinj := injOn_insert_length ρ hρ (fun x hx => (q4 x hx).2) q6
      have hcard : #(p.2.image (col ρ (Lq ++ [q.2]))) <
          #((insert Lq.length q.2).image (col ρ (Lq ++ [q.2]))) := by
        rw [card_image_of_injOn hinj, card_insert_of_notMem hnot, q5]
        exact card_image_le.trans_lt (by omega)
      obtain ⟨e, he, hne⟩ := exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨y, hy, rfl⟩ := mem_image.1 he
      refine ⟨y, ?_, ?_, hne⟩ <;> rcases mem_insert.1 hy with rfl | hy
      · exact hpq
      · exact (q4 y hy).1
      · simp
      · exact (q4 y hy).2.trans (by simp)
    have hpick : pick ρ Lp (q.1 ++ [q.2]) p.2 = hex.choose := by
      unfold pick
      split
      · rfl
      · contradiction
    have hx := hex.choose_spec
    rw [← hpick, hLB] at hx
    set x := pick ρ Lp (q.1 ++ [q.2]) p.2
    have hxp : x ∉ p.2 := fun h => absurd hx.1 (not_le.2 (p4 x h).2)
    rw [hforce]
    unfold Good
    dsimp only
    rw [hL']
    have h2k := Nat.one_le_two_pow (n := k)
    refine ⟨by rw [List.length_append, List.length_append, List.length_singleton, p1, q1,
      pow_succ]; omega, hA, fun z hz b hb => ?_, fun y hy => ?_, by
      rw [card_insert_of_notMem hxp, p5], ?_, fun z hz u hu u' hu' hne => ?_, ?_⟩
    · by_cases hz' : z < Lp.length
      · rw [← hLB, List.getD_append _ _ _ _ hz'] at hb
        exact p3 z hz b hb
      · exact (show L.length ≤ Lp.length by simp [Lp]).trans (hC z (by omega) b hb)
    · rcases mem_insert.1 hy with rfl | hy
      · exact ⟨(show L.length ≤ Lp.length by simp [Lp]).trans hx.1, hx.2.1⟩
      · exact ⟨(p4 y hy).1, (p4 y hy).2.trans_le (by simp [Lq])⟩
    · rw [coe_insert, Set.injOn_insert (by simpa using hxp)]
      refine ⟨fun a ha b hb hab => p6 ha hb ?_,
        fun ⟨b, hb, hbc⟩ => hx.2.2 (mem_image.2 ⟨b, hb, hbc⟩)⟩
      rwa [← hLB, col_append _ _ _ (p4 a ha).2, col_append _ _ _ (p4 b hb).2] at hab
    · rw [getD_snoc] at hu hu'
      split_ifs at hu hu' with h1 h2
      · rw [linked_append h1.le]
        by_cases hz' : z < Lp.length
        · rw [List.getD_append _ _ _ _ hz'] at hu hu'
          rw [linked_append hz'.le]
          exact p7 z hz u hu u' hu' hne
        · exact q7 z (by omega) u hu u' hu' hne
      · subst h2
        rw [linked_append le_rfl]
        exact q8 u hu u' hu' hne
      · simp at hu
    · intro a ha b hb hab hl
      rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
      · exact hab rfl
      · exact absurd (le_of_linked hA hC hl hx.1) (by have := (p4 b hb).2; omega)
      · exact absurd (le_of_linked hA hC hl.symm hx.1) (by have := (p4 a ha).2; omega)
      · have := linked_of_lt hA hC hl (p4 a ha).2 (p4 b hb).2
        rw [← hLB, linked_append le_rfl] at this
        exact p8 a ha b hb hab this

/-- **For every proper deterministic online coloring rule and every k ≥ 1, some forest with
2^(k−1) vertices and an order of arrival make the rule use at least k colors.** Let $\rho$ be a
proper deterministic online coloring rule and $k \ge 1$. Then there is an arrival list of
$2^{k-1}$ vertices whose graph is a forest, on which $\rho$ gives at least $k$ distinct colors.

Source: D. R. Bean, *Effective coloration*, Journal of Symbolic Logic 41 (1976); A. Gyárfás and
J. Lehel, *On-line and first fit colorings of graphs*, Journal of Graph Theory 12 (1988). -/
theorem exists_le_card_colors (ρ : Rule) (hρ : ρ.IsProper) {k : ℕ} (hk : 1 ≤ k) :
    ∃ G : List (Finset ℕ), G.length = 2 ^ (k - 1) ∧ IsArrival G ∧ (graph G).IsAcyclic ∧
      k ≤ (colors ρ G).toFinset.card := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    good_force ρ hρ (k - 1) [] (fun a ha => by simp at ha)
  set P := force ρ (k - 1) []
  simp only [List.nil_append, List.length_nil] at h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hA, -⟩ := snoc_closed h2 h3 h4
  have hnot : P.1.length ∉ P.2 := fun h => (h4 _ h).2.false
  refine ⟨P.1 ++ [P.2], by simp [h1]; have := Nat.one_le_two_pow (n := k - 1); omega, hA,
    (isAcyclic_iff hA).2 fun v u hu u' hu' hne => ?_, ?_⟩
  · rw [getD_snoc] at hu hu'
    split_ifs at hu hu' with hv1 hv2
    · rw [linked_append hv1.le]
      exact h7 v (Nat.zero_le _) u hu u' hu' hne
    · subst hv2
      rw [linked_append le_rfl]
      exact h8 u hu u' hu' hne
    · simp at hu
  · have hinj := injOn_insert_length ρ hρ (fun x hx => (h4 x hx).2) h6
    calc k = #(insert P.1.length P.2) := by rw [card_insert_of_notMem hnot, h5]; omega
      _ = #((insert P.1.length P.2).image (col ρ (P.1 ++ [P.2]))) :=
          (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card fun c hc => by
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
          have hy' : y < (colors ρ (P.1 ++ [P.2])).length := by
            rw [length_colors]
            rcases mem_insert.1 hy with rfl | hy
            · simp
            · have := (h4 y hy).2; simp; omega
          rw [List.mem_toFinset, col, List.getD_eq_getElem _ _ hy']
          exact List.getElem_mem _

end Cslib.Algorithms.Lean.Online.ForestColoring
