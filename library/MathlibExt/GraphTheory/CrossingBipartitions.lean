/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Crossing bipartitions and their structural tree

Choose the shore away from a fixed root. For noncrossing cuts these shores form an inclusion
hierarchy. Its cover graph has exactly one edge for each distinct unoriented cut, without
adding any extra splits to complete a binary hierarchy.
-/

open scoped BigOperators

@[expose] public section

namespace MathlibExt.GraphTheory.CrossingBipartitionsWanted

universe u

/-- Crossing data on a vertex set `V`: a relation `Crosses` on subsets of `V` under which `S`
and `T` cross exactly when the four corners `S ∩ T`, `S \ T`, `T \ S` and `V \ (S ∪ T)` are all
nonempty, and a predicate `CrossingFree` on families of subsets that holds exactly when no two
members of the family cross. -/
structure CrossingBipartitions (V : Type u) where
  /-- The relation on representatives of unordered complementary bipartitions. -/
  Crosses : Set V → Set V → Prop
  /-- Two representatives cross exactly when all four corners are nonempty. -/
  crosses_iff : ∀ S T : Set V, Crosses S T ↔
    (S ∩ T).Nonempty ∧ (S \ T).Nonempty ∧ (T \ S).Nonempty ∧
      (Set.univ \ (S ∪ T)).Nonempty
  /-- The predicate on families of representatives. -/
  CrossingFree : Set (Set V) → Prop
  /-- A family is crossing-free exactly when no two of its members cross. -/
  crossingFree_iff : ∀ F : Set (Set V), CrossingFree F ↔
    ∀ S ∈ F, ∀ T ∈ F, ¬ Crosses S T

/-- For disjoint `A` and `B`, the total weight of edges joining them, counting each
undirected edge once. Weights are indexed by unordered endpoint pairs. -/
noncomputable def weightBetween {V : Type u} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (A B : Set V) : ℝ := by
  classical
  exact ∑ p : V × V, if p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 then w s(p.1, p.2) else 0

/-- **Crossing vertex bipartitions.** Two shores $S,T$ of a finite vertex set $V$ cross when
$S\cap T$, $S\setminus T$, $T\setminus S$, and $V\setminus(S\cup T)$ are all nonempty.
A family is crossing-free when no two members cross. Complementing a shore does not change
which bipartitions cross.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§2, p. 2 of the English translation](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2). -/
def crossingBipartitions (V : Type u) [Fintype V] : CrossingBipartitions V := by
  let crosses (S T : Set V) := (S ∩ T).Nonempty ∧ (S \ T).Nonempty ∧ (T \ S).Nonempty ∧
    ((↑(Finset.univ : Finset V) : Set V) \ (S ∪ T)).Nonempty
  exact {
    Crosses := crosses
    crosses_iff := fun S T ↦ by simp [crosses]
    CrossingFree := fun F ↦ ∀ S ∈ F, ∀ T ∈ F, ¬ crosses S T
    crossingFree_iff := fun _ ↦ Iff.rfl }

variable {V : Type u} [Fintype V]

/-- **Shore away from a root.** Orient a bipartition at $r$ by choosing its side not containing
$r$. The two complementary representatives give the same oriented shore.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§2, pp. 2–4](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2),
for the tree of parallel cuts. The root convention here works for any vertex set. -/
noncomputable def awayShore (r : V) (S : Set V) : Set V := by
  classical exact if r ∈ S then Sᶜ else S

omit [Fintype V] in
@[simp] private theorem root_not_mem (r : V) (S : Set V) : r ∉ awayShore r S := by
  classical by_cases h : r ∈ S <;> simp [awayShore, h]

private theorem no_cross (S T : Set V) : ¬ (crossingBipartitions V).Crosses S T ↔
    Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = Set.univ := by
  classical
  rw [(crossingBipartitions V).crosses_iff]
  simp only [← Set.compl_eq_univ_sdiff]
  simp only [Set.nonempty_iff_ne_empty, ne_eq, not_and_or, not_not, Set.sdiff_eq_empty,
    Set.compl_empty_iff, Set.disjoint_iff_inter_eq_empty]

private theorem compl_left (S T : Set V) : (crossingBipartitions V).Crosses Sᶜ T ↔
    (crossingBipartitions V).Crosses S T := by
  have h1 : Sᶜ ∩ T = T \ S := by ext; simp; tauto
  have h2 : Sᶜ \ T = (S ∪ T)ᶜ := by ext; simp
  have h3 : T \ Sᶜ = S ∩ T := by ext; simp; tauto
  have h4 : (Sᶜ ∪ T)ᶜ = S \ T := by ext; simp
  simp only [(crossingBipartitions V).crosses_iff, ← Set.compl_eq_univ_sdiff]
  rw [h1, h2, h3, h4]; tauto

private theorem crosses_symm (S T : Set V) : (crossingBipartitions V).Crosses S T ↔
    (crossingBipartitions V).Crosses T S := by
  simp only [(crossingBipartitions V).crosses_iff, ← Set.compl_eq_univ_sdiff]
  rw [Set.inter_comm S T, Set.union_comm S T]; tauto

/-- **Rooting a crossing-free family.** A family of finite vertex bipartitions is crossing-free
if and only if the shores away from any one fixed vertex are laminar: every two are nested or
disjoint. This criterion does not depend on which representatives were originally supplied.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§2, p. 2](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2),
for crossing and parallel cuts; the fixed-root laminarity criterion is derived here. -/
theorem crossingFree_iff_rooted_laminar (r : V) (F : Set (Set V)) :
    (crossingBipartitions V).CrossingFree F ↔ ∀ A ∈ awayShore r '' F, ∀ B ∈ awayShore r '' F,
      Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  classical
  have flip (S T : Set V) : (crossingBipartitions V).Crosses (awayShore r S) T ↔
      (crossingBipartitions V).Crosses S T := by
    by_cases h : r ∈ S <;> simp [awayShore, h, compl_left]
  have pair (S T : Set V) : ¬ (crossingBipartitions V).Crosses S T ↔
      Disjoint (awayShore r S) (awayShore r T) ∨ awayShore r S ⊆ awayShore r T ∨
        awayShore r T ⊆ awayShore r S := by
    rw [← flip S T, crosses_symm, ← flip T, crosses_symm, no_cross]
    have no : awayShore r S ∪ awayShore r T ≠ Set.univ := fun eq ↦ by
      have mem : r ∈ awayShore r S ∪ awayShore r T := eq ▸ Set.mem_univ _
      exact mem.elim (root_not_mem r S) (root_not_mem r T)
    tauto
  rw [(crossingBipartitions V).crossingFree_iff]
  constructor
  · rintro h _ ⟨S, hs, rfl⟩ _ ⟨T, ht, rfl⟩; exact (pair S T).mp (h _ hs _ ht)
  · intro h S hs T ht; exact (pair S T).mpr (h _ ⟨S, hs, rfl⟩ _ ⟨T, ht, rfl⟩)

open SimpleGraph

section Hierarchy

variable {α : Type*} [PartialOrder α] [Finite α]

private theorem climb {K : SimpleGraph α} {u v : α} (h : u ≤ v)
    (step : ∀ x y : α, u ≤ x → x ⋖ y → y ≤ v → K.Adj x y) : K.Reachable u v := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.toLocallyFiniteOrder (α := α)
  have path := le_iff_reflTransGen_covBy.mp h
  have go {w : α} (p : Relation.ReflTransGen (fun x y : α ↦ x ⋖ y) u w) :
      w ≤ v → u ≤ w ∧ K.Reachable u w := by
    induction p with
    | refl => exact fun _ ↦ ⟨le_rfl, .refl _⟩
    | tail q edge ih =>
      intro finish; obtain ⟨start, reach⟩ := ih (edge.le.trans finish)
      exact ⟨start.trans edge.le, reach.trans (step _ _ start edge finish).reachable⟩
  exact (go path le_rfl).2

omit [Finite α] in
private theorem no_other_parent (upper : ∀ x y z : α, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y)
    {a b c : α} (ab : a ⋖ b) (ac : a ⋖ c) : b = c := by
  rcases upper a b c ab.le ac.le with bc | cb
  · exact (ac.eq_or_eq ab.le bc).resolve_left ab.lt.ne.symm
  · exact ((ab.eq_or_eq ac.le cb).resolve_left ac.lt.ne.symm).symm

-- The only cover leaving the descendants of a is the cover from a to its parent.
omit [Finite α] in
private theorem preserved (upper : ∀ x y z : α, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y)
    {a b : α} (ab : a ⋖ b) {x y : α} (edge : ((hasse α).deleteEdges {s(a, b)}).Adj x y) :
    x ≤ a ↔ y ≤ a := by
  have ascend {i j : α} (ij : i ⋖ j) (hne : s(i, j) ≠ s(a, b)) (hi : i ≤ a) : j ≤ a := by
    rcases upper i j a ij.le hi with ok | aj
    · exact ok
    · rcases ij.eq_or_eq hi aj with rfl | rfl
      · exact (hne (no_other_parent upper ij ab ▸ rfl)).elim
      · exact le_rfl
  obtain ⟨adj, hn⟩ := deleteEdges_adj.mp edge
  rcases hasse_adj.mp adj with xy | yx
  · exact ⟨ascend xy hn, xy.le.trans⟩
  · exact ⟨yx.le.trans, ascend yx (fun h ↦ hn (Sym2.eq_swap.trans h))⟩

private theorem cut_reach (upper : ∀ x y z : α, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y)
    (root : α) (top : ∀ x, x ≤ root) {a b : α} (ab : a ⋖ b) (x : α) :
    ((hasse α).deleteEdges {s(a, b)}).Reachable root x ↔ ¬ x ≤ a := by
  constructor
  · intro reach hx
    rw [reachable_iff_reflTransGen] at reach
    have h := reach.trans_induction_on (motive := fun {u v} _ ↦ u ≤ a ↔ v ≤ a)
      (fun _ ↦ Iff.rfl) (fun e ↦ preserved upper ab e) (fun _ _ h k ↦ h.trans k)
    exact ab.lt.not_ge ((top b).trans (h.mpr hx))
  · intro hx; apply Reachable.symm; apply climb (top x)
    intro i j hi ij _
    refine deleteEdges_adj.mpr ⟨hasse_adj.mpr (.inl ij), ?_⟩; intro bad
    rcases Sym2.eq_iff.mp bad with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hx hi
    · exact hx (hi.trans ij.le)

private theorem hierarchy_tree (upper : ∀ x y z : α, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y)
    (root : α) (top : ∀ x, x ≤ root) : (hasse α).IsTree := by
  have up (x : α) : (hasse α).Reachable x root :=
    climb (top x) (fun _ _ _ h _ ↦ hasse_adj.mpr (.inl h))
  refine ⟨{preconnected := fun u v ↦ (up u).trans (up v).symm, nonempty := ⟨root⟩}, ?_⟩
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  have bridge {x y : α} (xy : x ⋖ y) : (hasse α).IsBridge s(x, y) := by
    apply isBridge_iff.mpr; intro reach
    have hr := (cut_reach upper root top xy y).mpr xy.lt.not_ge
    exact (cut_reach upper root top xy x).mp (hr.trans reach.symm) le_rfl
  intro x y edge; rcases hasse_adj.mp edge with xy | yx
  · exact bridge xy
  · rw [Sym2.eq_swap]; exact bridge yx

end Hierarchy

private theorem build_tree (r : V) (F : Set (Set V))
    (free : (crossingBipartitions V).CrossingFree F)
    (proper : ∀ S ∈ F, S.Nonempty ∧ Sᶜ.Nonempty) :
    ∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (φ : V → W), T.IsTree ∧
      Set.BijOn (fun e : Sym2 W ↦ {x : V | ¬ (T.deleteEdges {e}).Reachable (φ r) (φ x)})
        T.edgeSet (awayShore r '' F) ∧
      ∀ x y, φ x = φ y ↔ ∀ S ∈ F, (x ∈ S ↔ y ∈ S) := by
  classical
  let L := awayShore r '' F
  let W := ↥(insert Set.univ L)
  let root : W := ⟨Set.univ, .inl rfl⟩
  have top (x : W) : x ≤ root := Set.subset_univ _
  have lam := (crossingFree_iff_rooted_laminar r F).mp free
  have nonempty (A : W) : A.val.Nonempty := by
    rcases A.property with h | ⟨S, hS, h⟩
    · rw [h]; exact ⟨r, Set.mem_univ _⟩
    · rw [← h]; by_cases hr : r ∈ S <;> simp [awayShore, hr, proper S hS]
  have chain {A B : W} {x : V} (ha : x ∈ A.val) (hb : x ∈ B.val) : A ≤ B ∨ B ≤ A := by
    rcases A.property with h | hA
    · exact .inr (show B.val ⊆ A.val by rw [h]; exact Set.subset_univ _)
    rcases B.property with h | hB
    · exact .inl (show A.val ⊆ B.val by rw [h]; exact Set.subset_univ _)
    rcases lam _ hA _ hB with dis | sub | sub
    · exact (Set.disjoint_left.mp dis ha hb).elim
    · exact .inl sub
    · exact .inr sub
  have upper (x y z : W) (xy : x ≤ y) (xz : x ≤ z) : y ≤ z ∨ z ≤ y := by
    obtain ⟨v, hv⟩ := nonempty x; exact chain (xy hv) (xz hv)
  have least (x : V) : ∃ c : W, x ∈ c.val ∧ ∀ C : W, x ∈ C.val → c ≤ C := by
    let choices := {C : W | x ∈ C.val}
    obtain ⟨c, hc⟩ := (Set.toFinite choices).exists_minimal ⟨root, Set.mem_univ x⟩
    refine ⟨c, hc.prop, fun C h ↦ ?_⟩
    exact (chain hc.prop h).elim id (hc.le_of_le h)
  let φ (x : V) : W := (least x).choose
  have mem (x : V) : x ∈ (φ x).val := (least x).choose_spec.1
  have basis (x : V) (A : W) : φ x ≤ A ↔ x ∈ A.val :=
    ⟨fun h ↦ h (mem x), (least x).choose_spec.2 A⟩
  have φr : φ r = root := by
    rcases (φ r).property with h | ⟨S, _, h⟩
    · exact Subtype.ext h
    · exact (root_not_mem r S (h.symm ▸ mem r)).elim
  let T := hasse W
  let shore := fun e : Sym2 W ↦ {x : V | ¬ (T.deleteEdges {e}).Reachable (φ r) (φ x)}
  have cut {a b : W} (ab : a ⋖ b) : shore s(a, b) = a.val := by
    ext x; change ¬ ((hasse W).deleteEdges {s(a, b)}).Reachable (φ r) (φ x) ↔ _
    rw [φr, cut_reach upper root top ab, not_not, basis]
  have orient {e : Sym2 W} (he : e ∈ T.edgeSet) : ∃ a b : W, a ⋖ b ∧ e = s(a, b) := by
    obtain ⟨x, y⟩ := e; rcases hasse_adj.mp he with xy | yx
    · exact ⟨x, y, xy, rfl⟩
    · exact ⟨y, x, yx, Sym2.eq_swap⟩
  refine ⟨W, inferInstance, T, φ, hierarchy_tree upper root top, ?_, ?_⟩
  · change Set.BijOn shore T.edgeSet L
    refine ⟨?_, ?_, ?_⟩
    · intro e he; obtain ⟨a, b, ab, rfl⟩ := orient he
      rw [cut ab]; apply a.property.resolve_left
      intro h; have same : a = root := Subtype.ext h
      exact ab.lt.not_ge (same.symm ▸ top b)
    · intro e he g hg eq; obtain ⟨a, b, ab, rfl⟩ := orient he
      obtain ⟨c, d, cd, rfl⟩ := orient hg
      rw [cut ab, cut cd] at eq
      obtain rfl : a = c := Subtype.ext eq
      rw [no_other_parent upper ab cd]
    · intro A hA; let a : W := ⟨A,.inr hA⟩
      have ne : a ≠ root := by
        rintro eq; obtain ⟨S, _, hs⟩ := hA
        have h : r ∈ a.val := eq.symm ▸ Set.mem_univ r
        exact root_not_mem r S (hs.symm ▸ h)
      obtain ⟨b, ab, _⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne (top a) ne)
      exact ⟨s(a, b), hasse_adj.mpr (.inl ab), cut ab⟩
  · intro x y
    have same : (∀ A : W, x ∈ A.val ↔ y ∈ A.val) ↔ ∀ S ∈ F, x ∈ S ↔ y ∈ S := by
      constructor
      · intro h S hs
        have eq := h ⟨awayShore r S, .inr ⟨S, hs, rfl⟩⟩
        by_cases hr : r ∈ S
        · have hn : x ∉ S ↔ y ∉ S := by simpa [awayShore, hr] using eq
          tauto
        · simpa [awayShore, hr] using eq
      · intro h A; rcases A.property with hu | ⟨S, hS, heq⟩
        · simp [hu]
        · rw [← heq]; by_cases hr : r ∈ S <;> simp [awayShore, hr, h S hS]
    rw [← same]
    exact ⟨fun eq A ↦ by rw [← basis, ← basis, eq], fun h ↦ le_antisymm
      ((basis _ _).mpr ((h _).mpr (mem y))) ((basis _ _).mpr ((h _).mp (mem x)))⟩

-- Removing one edge from a connected graph leaves at most two connected components.
private theorem sides_connected {W : Type*} {T : SimpleGraph W} (hc : T.Connected) (root : W)
    (e : Sym2 W) (x y : W) (hx : ¬ (T.deleteEdges {e}).Reachable root x)
    (hy : ¬ (T.deleteEdges {e}).Reachable root y) : (T.deleteEdges {e}).Reachable x y := by
  obtain ⟨a, b⟩ := e
  let K := T.deleteEdges {s(a, b)}
  have part (v : W) : K.Reachable a v ∨ K.Reachable b v := by
    have h := (reachable_iff_reflTransGen ..).mp (hc.preconnected a v)
    induction h with
    | refl => exact .inl (.refl _)
    | @tail u w h h' ih =>
      by_cases same : s(u, w) = s(a, b)
      · rcases Sym2.eq_iff.mp same with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact .inr (.refl _)
        · exact .inl (.refl _)
      · have step : K.Adj u w := deleteEdges_adj.mpr ⟨h', same⟩
        exact ih.imp (fun r ↦ r.trans step.reachable) (fun r ↦ r.trans step.reachable)
  rcases part root with hr | hr
  · have xb := (part x).resolve_left (fun h ↦ hx (hr.symm.trans h))
    have yb := (part y).resolve_left (fun h ↦ hy (hr.symm.trans h))
    exact xb.symm.trans yb
  · have xa := (part x).resolve_right (fun h ↦ hx (hr.symm.trans h))
    have ya := (part y).resolve_right (fun h ↦ hy (hr.symm.trans h))
    exact xa.symm.trans ya

-- A path cannot use a second deleted edge if it cannot reach even one of that edge's ends.
private theorem avoid_edge {W : Type*} {T K : SimpleGraph W} (sub : K ≤ T) {x y a b : W}
    (h : K.Reachable x y) (no : ¬ K.Reachable x a) : (T.deleteEdges {s(a, b)}).Reachable x y := by
  obtain ⟨p⟩ := h
  refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p.mapLe sub, ?_⟩
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
  exact fun he ↦ no (p.reachable_of_mem_support p.start_mem_support
    (p.fst_mem_support_of_mem_edges he))

private theorem pullbacks_non_crossing {W : Type*} {T : SimpleGraph W} (hc : T.Connected)
    (φ : V → W) (root : W) (e f : Sym2 W) :
    let side := fun g : Sym2 W ↦ {x : V | ¬ (T.deleteEdges {g}).Reachable root (φ x)}
    ¬ (crossingBipartitions V).Crosses (side e) (side f) := by
  intro side
  rw [(crossingBipartitions V).crosses_iff]
  rintro ⟨⟨i, hi, hj⟩, ⟨j, ja, jb⟩, ⟨k, ka, kb⟩, _⟩
  obtain ⟨a, b⟩ := f
  classical
  by_cases h : (T.deleteEdges {e}).Reachable root a
  · have path := sides_connected hc root e (φ i) (φ j) hi ja
    have no : ¬ (T.deleteEdges {e}).Reachable (φ i) a := fun h' ↦ hi (h.trans h'.symm)
    have link := avoid_edge (b := b) (T.deleteEdges_le {e}) path no
    have source : (T.deleteEdges {s(a, b)}).Reachable root (φ j) := not_not.mp jb
    exact hj (source.trans link.symm)
  · have path : (T.deleteEdges {e}).Reachable root (φ k) := not_not.mp kb
    exact ka (avoid_edge (T.deleteEdges_le {e}) path h)

/-- **Exact tree representation of crossing-free bipartitions.** Fix a vertex $r$ and a
family of bipartitions of a finite vertex set, each with two nonempty shores. It is crossing-free
if and only if there is a finite tree and a map from the original vertices to its nodes such that
deleting an edge gives a shore away from the image of $r$ whose inverse image is the
prescribed shore.
This correspondence is bijective on the tree edges (complementary representatives count only
once). Two original vertices have the same image exactly when no prescribed cut separates
them. Unlabelled tree nodes are permitted.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§2, proposition on the structural tree and footnote 5, pp. 2–4](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2).
The proposition concerns the parallel minimum cuts; footnote 5 observes that the construction
uses only a finite system of parallel bipartitions. -/
theorem crossingFree_iff_structural_tree (r : V) (F : Set (Set V))
    (proper : ∀ S ∈ F, S.Nonempty ∧ Sᶜ.Nonempty) :
    (crossingBipartitions V).CrossingFree F ↔
      ∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (φ : V → W), T.IsTree ∧
        Set.BijOn (fun e : Sym2 W ↦ {x : V | ¬ (T.deleteEdges {e}).Reachable (φ r) (φ x)})
          T.edgeSet (awayShore r '' F) ∧
        ∀ x y, φ x = φ y ↔ ∀ S ∈ F, (x ∈ S ↔ y ∈ S) := by
  refine ⟨fun h ↦ build_tree r F h proper, ?_⟩
  rintro ⟨W, _, T, φ, hT, hbij, _⟩
  apply (crossingFree_iff_rooted_laminar r F).mpr
  intro A ha B hb
  obtain ⟨e, _, eqA⟩ := hbij.surjOn ha
  obtain ⟨f, _, eqB⟩ := hbij.surjOn hb
  have h := pullbacks_non_crossing hT.connected φ (φ r) e f
  dsimp only at eqA eqB h; rw [eqA, eqB] at h
  have away {U : Set V} (hu : U ∈ awayShore r '' F) : r ∉ U := by
    obtain ⟨S, _, rfl⟩ := hu; exact root_not_mem r S
  have notFull : A ∪ B ≠ Set.univ := fun eq ↦ by
    have mem : r ∈ A ∪ B := eq ▸ Set.mem_univ _
    exact mem.elim (away ha) (away hb)
  have := (no_cross A B).mp h; tauto

section Weights

variable (G : SimpleGraph V) (w : Sym2 V → ℝ)

private theorem between_comm (A B : Set V) : weightBetween G w A B = weightBetween G w B A := by
  classical
  simp only [weightBetween, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  rw [Sym2.eq_swap (a := x) (b := y), G.adj_comm x y]; simp [and_left_comm]

/-- **Exact uncrossing identities for weighted cuts.** For a finite undirected simple graph,
write $c(S)$ for the weight from $S$ to its complement. The submodularity slack is twice the weight
between $S\setminus T$ and $T\setminus S$. Its posimodularity slack, comparing the two differences
instead of the intersection and union, is twice the weight between $S\cap T$ and the exterior
of $S\cup T$. The equalities allow signed weights and empty corners.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§3, proof of the quadrangle lemma, p. 4](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=4),
for the four-corner accounting for crossing minimum cuts. The signed-weight identities for
arbitrary shores are derived here; an empty shore has cut weight zero in this convention. -/
theorem cut_uncrossing_identities (S T : Set V) :
    let c := fun A : Set V ↦ weightBetween G w A Aᶜ
    c S + c T = c (S ∩ T) + c (S ∪ T) + 2 * weightBetween G w (S \ T) (T \ S) ∧
    c S + c T = c (S \ T) + c (T \ S) + 2 * weightBetween G w (S ∩ T) (S ∪ T)ᶜ := by
  classical
  intro c
  have sub (U : Set V) : c S + c U = c (S ∩ U) + c (S ∪ U) +
      2 * weightBetween G w (S \ U) (U \ S) := by
    rw [two_mul]
    nth_rw 2 [between_comm G w (S \ U) (U \ S)]
    simp only [c, weightBetween, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; rintro ⟨u, v⟩ _
    by_cases a : u ∈ S <;> by_cases b : u ∈ U <;> by_cases d : v ∈ S <;>
      by_cases e : v ∈ U <;> simp [a, b, d, e, add_comm]
  refine ⟨sub T, ?_⟩
  have comp (A : Set V) : c Aᶜ = c A := by simpa [c] using between_comm G w Aᶜ A
  have h := sub Tᶜ
  have cup : S ∪ Tᶜ = (T \ S)ᶜ := by ext; simp; tauto
  have left : S \ Tᶜ = S ∩ T := by ext; simp
  have right : Tᶜ \ S = (S ∪ T)ᶜ := by ext; simp; tauto
  rw [comp, cup, comp, left, right] at h; exact h

end Weights

end MathlibExt.GraphTheory.CrossingBipartitionsWanted
