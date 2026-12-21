/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# Four colors suffice in the vertex-coloring game on a forest

Source: Charles Dunn, Victor Larsen, Kira Lindke, Troy Retter and Dustin Toci,
[*The game chromatic number of trees and forests*](https://arxiv.org/abs/1410.5223v1),
v1, 20 October 2014, §2, Theorem 4, credited there to Faigle, Kern, Kierstead and Trotter.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ForestColoring

open SimpleGraph Finset

variable {V : Type*}

/-- **A legal move in the vertex-coloring game.**
For a simple graph $G$ on vertices $V$ and a palette of $k$ colors, a partial assignment $b$
leaves some vertices blank. A move assigns color $c$ to a currently blank vertex $v$ only when
no neighbor of $v$ already has $c$.

Source: Dunn, Larsen, Lindke, Retter and Toci, [arXiv:1410.5223v1](https://arxiv.org/abs/1410.5223v1),
20 October 2014, §1, p. 1. -/
def Legal {k : ℕ} (G : SimpleGraph V) (b : V → Option (Fin k)) (v : V) (c : Fin k) : Prop :=
  b v = none ∧ ∀ w, G.Adj v w → b w ≠ some c

/-- **Forced proper completion in the alternating coloring game.**
Let $G$ be a simple graph on a vertex type with decidable equality. Given natural numbers
$h,k$ and a partial assignment $b$ from $k$ colors, Alice has at most $h$ moves counting both
players to reach a full proper coloring. A blank vertex
with no available color loses immediately for Alice. A turn assigns a legal color to one blank;
Alice chooses on her turn (`true`) and must succeed against every Bob choice on his (`false`).
Neither player may pass.

Source: Dunn, Larsen, Lindke, Retter and Toci, [arXiv:1410.5223v1](https://arxiv.org/abs/1410.5223v1),
20 October 2014, §1, p. 1; the bounded play predicate is used here. -/
def CanFinish [DecidableEq V] {k : ℕ} (G : SimpleGraph V) : ℕ → Bool → (V → Option (Fin k)) → Prop
  | 0, _, b => (∀ v, b v ≠ none) ∧ ∀ v w, G.Adj v w → b v ≠ b w
  | h + 1, alice, b => ((∀ v, b v ≠ none) ∧ ∀ v w, G.Adj v w → b v ≠ b w) ∨
      (∃ v, b v = none) ∧ (∀ v, b v = none → ∃ c, Legal G b v c) ∧
        if alice then ∃ v c, Legal G b v c ∧ CanFinish G h false (Function.update b v (some c))
        else ∀ v c, Legal G b v c → CanFinish G h true (Function.update b v (some c))

-- Orient every edge towards a root, chosen separately in each connected component.
private theorem rooting (G : SimpleGraph V) (hf : G.IsAcyclic) :
    ∃ (p : V → V) (r : V → ℕ), (∀ v, p v = v ∨ r (p v) < r v) ∧
      ∀ v w, G.Adj v w → p v = w ∨ p w = v := by
  classical
  let root (v : V) := (G.connectedComponentMk v).nonempty_supp.some
  have reach (v : V) : G.Reachable (root v) v :=
    ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem
  let r (v : V) := G.dist (root v) v
  let nearer (v w : V) : Prop := G.Adj v w ∧ r w < r v
  have unique (v w z : V) (hw : nearer v w) (hz : nearer v z) : w = z := by
    obtain ⟨P, hP, _⟩ := (reach v).exists_path_of_dist
    have same (y : V) (hy : nearer v y) : y = P.penultimate := by
      have hr : root v = root y := congrArg (fun c : G.ConnectedComponent => c.nonempty_supp.some)
        (ConnectedComponent.sound hy.1.reachable)
      obtain ⟨Q, _, hlen⟩ := ((reach v).trans hy.1.reachable).exists_path_of_dist
      have hlt := hy.2
      change G.dist (root y) y < G.dist (root v) v at hlt
      rw [← hr] at hlt
      have hdist := hf.dist_eq_dist_add_one_of_adj_of_reachable _ hy.1 (reach v)
      have hpath := (Q.concat hy.1.symm).isPath_of_length_eq_dist (by
        rw [Walk.length_concat]; omega)
      have he := Subtype.mk.inj ((hf.subsingleton_path _ _).elim ⟨Q.concat hy.1.symm, hpath⟩
        ⟨P, hP⟩)
      rw [← he, Walk.penultimate_concat]
    exact (same w hw).trans (same z hz).symm
  let p (v : V) := if h : ∃ w, nearer v w then h.choose else v
  have picks {v w : V} (h : nearer v w) : p v = w := by
    have he : ∃ z, nearer v z := ⟨w, h⟩
    exact (dite_eq_left he).trans (unique _ _ _ he.choose_spec h)
  refine ⟨p, r, fun v => ?_, fun v w hv => ?_⟩
  · by_cases h : ∃ w, nearer v w
    · exact Or.inr ((show p v = h.choose from dite_eq_left h) ▸ h.choose_spec.2)
    · exact Or.inl (dite_eq_right h)
  · have hr : root v = root w := congrArg (fun c : G.ConnectedComponent => c.nonempty_supp.some)
      (ConnectedComponent.sound hv.reachable)
    have hn : r v ≠ r w := by simpa only [r, ← hr] using hf.dist_ne_of_adj hv (reach v)
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inr (picks ⟨hv.symm, h⟩)
    · exact Or.inl (picks ⟨hv, h⟩)

variable [DecidableEq V]

private def kids (p : V → V) (A : Finset V) (v : V) := A.filter (fun u => p u = v ∧ u ≠ v)
private abbrev Closed (p : V → V) (A : Finset V) := ∀ v ∈ A, p v ∈ A

private theorem no_kids {p : V → V} {A : Finset V} (hA : Closed p A) {v : V} (hv : v ∉ A) :
    kids p A v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu, he, _⟩ := mem_filter.mp hu
  exact hv (he ▸ hA u hu)

private theorem kids_insert (p : V → V) (B : Finset V) (x v : V) (hx : x ∉ B) :
    (kids p (insert x B) v).card =
      (kids p B v).card + if p x = v ∧ x ≠ v then 1 else 0 := by
  have hn : x ∉ kids p B v := fun h => hx (mem_filter.mp h).1
  simp only [kids, filter_insert]; split_ifs <;> simp_all [kids]

-- Extend the active set up the parent chain. Only one old vertex can gain an active child.
private structure Ext (p : V → V) (r : V → ℕ) (A : Finset V) (x : V) (B : Finset V) (e : V) :
    Prop where
  sub : A ⊆ B
  tip : x ∈ B
  closed : Closed p B
  old (v) : v ∈ A → (kids p B v).card ≤ (kids p A v).card + if v = e then 1 else 0
  fresh (v) : v ∉ A → (kids p B v).card ≤ 1
  depth (v) : v ∈ B → v ∉ A → r v ≤ r x
  leaf : x ∉ A → kids p B x = ∅

private theorem extend {p : V → V} {r : V → ℕ} (hpar : ∀ v, p v = v ∨ r (p v) < r v)
    {A : Finset V} (hA : Closed p A) (x : V) : ∃ B e, Ext p r A x B e := by
  classical
  by_cases hx : x ∈ A
  · exact ⟨A, x, Subset.rfl, hx, hA, fun v _ => Nat.le_add_right ..,
      fun v h => by simp [no_kids hA h], fun _ h hn => (hn h).elim, fun hn => (hn hx).elim⟩
  have finish (h : p x = x ∨ p x ∈ A) : ∃ B e, Ext p r A x B e := by
    refine ⟨insert x A, p x, subset_insert .., mem_insert_self .., ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv; rcases mem_insert.mp hv with rfl | hv
      · simpa [mem_insert] using h
      · exact mem_insert_of_mem (hA _ hv)
    · intro v _; rw [kids_insert _ _ _ _ hx]; split_ifs <;> grind
    · intro v hv; rw [kids_insert _ _ _ _ hx, no_kids hA hv]; split_ifs <;> simp
    · intro v hv hn; rcases mem_insert.mp hv with rfl | h'
      · exact le_rfl
      · contradiction
    · intro _; have he := no_kids hA hx
      simpa only [kids, filter_insert, ne_self_iff_false, and_false, ite_false] using he
  by_cases hs : p x = x
  · exact finish (Or.inl hs)
  by_cases hp : p x ∈ A
  · exact finish (Or.inr hp)
  have hr := (hpar x).resolve_left hs
  obtain ⟨B, e, H⟩ := extend hpar hA (p x)
  have hxB : x ∉ B := fun h => hr.not_ge (H.depth _ h hx)
  refine ⟨insert x B, e, H.sub.trans (subset_insert ..), mem_insert_self .., ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_of_mem H.tip
    · exact mem_insert_of_mem (H.closed _ hv)
  · intro v hv; have hne : p x ≠ v := fun h => hp (h ▸ hv)
    simpa only [kids_insert _ _ _ _ hxB, hne, false_and, ite_false, add_zero] using H.old v hv
  · intro v hv; rw [kids_insert _ _ _ _ hxB]
    by_cases he : p x = v
    · subst v; rw [H.leaf hp]; simp [Ne.symm hs]
    · simpa [he] using H.fresh v hv
  · intro v hv hn; rcases mem_insert.mp hv with rfl | hv
    · exact le_rfl
    · exact (H.depth _ hv hn).trans hr.le
  · intro _; have he := no_kids H.closed hxB
    simpa only [kids, filter_insert, ne_self_iff_false, and_false, ite_false] using he
termination_by r x

-- Active vertices contain every colored vertex and are closed towards the roots. After Alice
-- moves, each blank has at most one active child. Bob's move activates its chain to the old
-- active set: newly active vertices have at most one active child, and at most one old blank
-- can now have two. Even that blank has at most three colored neighbors, counting its parent.
private abbrev Board (V : Type*) := V → Option (Fin 4)
private abbrev Holds (A : Finset V) (b : Board V) := ∀ v, b v ≠ none → v ∈ A
private abbrev Good (p : V → V) (A : Finset V) (b : Board V) :=
  ∀ v, b v = none → (kids p A v).card ≤ 1
private structure Near (p : V → V) (A : Finset V) (b : Board V) : Prop where
  bound (v) : b v = none → (kids p A v).card ≤ 2
  unique (v w) : b v = none → b w = none → 1 < (kids p A v).card → 1 < (kids p A w).card → v = w

private theorem good_near {p : V → V} {A : Finset V} {b : Board V} (h : Good p A b) : Near p A b :=
  ⟨fun v hv => (h v hv).trans (by decide), fun v _ hv _ hb _ => (hb.not_ge (h v hv)).elim⟩

private theorem ready {G : SimpleGraph V} {p : V → V} (edge : ∀ v w, G.Adj v w → p v = w ∨ p w = v)
    {A : Finset V} {b : Board V} (hold : Holds A b) (h : Near p A b) (v : V) (hv : b v = none) :
    ∃ c, Legal G b v c := by
  classical
  let S := insert (p v) (kids p A v)
  let f (w : V) := (b w).getD 0
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, c ∉ S.image f := by
    by_contra! hall
    have hl := card_le_card (show univ ⊆ S.image f from fun i _ => hall i)
    have hu := card_image_le (s := S) (f := f)
    have hk := card_insert_le (p v) (kids p A v)
    change S.card ≤ _ at hk
    have hb := h.bound v hv
    simp only [card_univ, Fintype.card_fin] at hl
    omega
  refine ⟨c, hv, fun w hw he => hc (mem_image.mpr ⟨w, ?_, by simp [f, he]⟩)⟩
  rcases edge v w hw with hp | hp
  · exact mem_insert.mpr (Or.inl hp.symm)
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hold w (he ▸ Option.some_ne_none _), hp, hw.ne'⟩)

private theorem prepare {p : V → V} {r : V → ℕ} (hr : ∀ v, p v = v ∨ r (p v) < r v)
    {A : Finset V} {b : Board V} (hc : Closed p A) (hn : Near p A b) (hx : ∃ v, b v = none) :
    ∃ x B, b x = none ∧ A ⊆ B ∧ x ∈ B ∧ Closed p B ∧
      ∀ v, v ≠ x → b v = none → (kids p B v).card ≤ 1 := by
  classical
  by_cases bad : ∃ x, b x = none ∧ 1 < (kids p A x).card
  · obtain ⟨x, hx, hk⟩ := bad
    have hm : x ∈ A := by by_contra h; simp [no_kids hc h] at hk
    refine ⟨x, A, hx, Subset.rfl, hm, hc, fun v hv he => ?_⟩
    exact le_of_not_gt fun h => hv (hn.unique v x he hx h hk)
  have hg : Good p A b := fun v hv => le_of_not_gt fun h => bad ⟨v, hv, h⟩
  by_cases active : ∃ x ∈ A, b x = none
  · obtain ⟨x, hm, he⟩ := active
    exact ⟨x, A, he, Subset.rfl, hm, hc, fun v _ => hg v⟩
  obtain ⟨x, he⟩ := hx
  obtain ⟨B, _, H⟩ := extend hr hc x
  exact ⟨x, B, he, H.sub, H.tip, H.closed, fun v _ hv => H.fresh v fun h => active ⟨v, h, hv⟩⟩

private theorem bob_ext {p : V → V} {r : V → ℕ} {A B : Finset V} {e x : V} {b : Board V}
    (hg : Good p A b) (H : Ext p r A x B e) (c : Fin 4) :
    Near p B (Function.update b x (some c)) := by
  classical
  have bound (v : V) (he : Function.update b x (some c) v = none) :
      (kids p B v).card ≤ 1 + (if v = e then 1 else 0) := by
    have hx : v ≠ x := by rintro rfl; simp at he
    have hb : b v = none := by simpa [Function.update_of_ne hx] using he
    by_cases hm : v ∈ A
    · exact (H.old v hm).trans (Nat.add_le_add_right (hg v hb) _)
    · exact (H.fresh v hm).trans (Nat.le_add_right ..)
  refine ⟨fun v hv => (bound v hv).trans (by split_ifs <;> decide), ?_⟩
  intro v w hv hw hkv hkw
  have hbv := bound v hv
  have hbw := bound w hw
  split_ifs at hbv hbw <;> grind

private abbrev Proper (G : SimpleGraph V) (b : Board V) :=
  ∀ v w c, G.Adj v w → b v = some c → b w ≠ some c

private theorem proper_step {G : SimpleGraph V} {b : Board V} {x c} (hp : Proper G b)
    (hl : Legal G b x c) : Proper G (Function.update b x (some c)) := by
  intro v w d hvw hv hw
  by_cases h : v = x
  · subst v; rw [Function.update_self] at hv
    obtain rfl := Option.some.inj hv
    exact hl.2 w hvw (by simpa [Function.update_of_ne hvw.ne'] using hw)
  by_cases h' : w = x
  · subst w; rw [Function.update_self] at hw
    obtain rfl := Option.some.inj hw
    exact hl.2 v hvw.symm (by simpa [Function.update_of_ne h] using hv)
  exact hp v w d hvw (by simpa [Function.update_of_ne h] using hv)
    (by simpa [Function.update_of_ne h'] using hw)

private theorem hold_step {A B : Finset V} {b : Board V} {x : V} (c : Fin 4)
    (h : Holds A b) (hs : A ⊆ B) (hx : x ∈ B) : Holds B (Function.update b x (some c)) := by
  intro v hv; by_cases he : v = x
  · exact he ▸ hx
  · exact hs (h v (by simpa [Function.update_of_ne he] using hv))

variable [Fintype V]

private def blanks (b : Board V) := univ.filter (fun v => b v = none)

private theorem fewer {b : Board V} {x : V} (c : Fin 4) (hx : b x = none) :
    (blanks (Function.update b x (some c))).card < (blanks b).card := by
  have he : blanks (Function.update b x (some c)) = (blanks b).erase x := by
    ext v; by_cases h : v = x
    · subst v; simp [blanks]
    · simp [blanks, h]
  rw [he]; exact card_erase_lt_of_mem (by simp [blanks, hx])

private theorem force {G : SimpleGraph V} {p : V → V} {r : V → ℕ}
    (hr : ∀ v, p v = v ∨ r (p v) < r v) (edge : ∀ v w, G.Adj v w → p v = w ∨ p w = v)
    (h : ℕ) (alice : Bool) (b : Board V) (A : Finset V) (hc : Closed p A) (hold : Holds A b)
    (proper : Proper G b) (inv : if alice then Near p A b else Good p A b)
    (time : (blanks b).card ≤ h) : CanFinish G h alice b := by
  classical
  induction h generalizing alice b A with
  | zero =>
    have he : blanks b = ∅ := card_eq_zero.mp (by omega)
    have full (v : V) : b v ≠ none := fun hv => by
      have hm : v ∈ blanks b := by simp [blanks, hv]
      simp [he] at hm
    refine ⟨full, fun v w hw e => ?_⟩
    cases hv : b v with
    | none => exact (full v hv).elim
    | some c => exact proper v w c hw hv (e.symm.trans hv)
  | succ h ih =>
    by_cases empty : ∃ x, b x = none
    · right
      have hn : Near p A b := by cases alice <;> first | exact inv | exact good_near inv
      refine ⟨empty, ready edge hold hn, ?_⟩
      cases alice with
      | false =>
        intro x c hl
        obtain ⟨B, _, H⟩ := extend hr hc x
        exact ih true _ B H.closed (hold_step c hold H.sub H.tip) (proper_step proper hl)
          (bob_ext inv H c) (by have := fewer c hl.1; omega)
      | true =>
        obtain ⟨x, B, hx, hs, hm, hcl, hgood⟩ := prepare hr hc hn empty
        obtain ⟨c, hl⟩ := ready edge hold hn x hx
        refine ⟨x, c, hl, ih false _ B hcl (hold_step c hold hs hm) (proper_step proper hl) ?_
          (by have := fewer c hx; omega)⟩
        intro v hv; by_cases he : v = x
        · subst v; simp at hv
        · exact hgood v he (by simpa [Function.update_of_ne he] using hv)
    · left
      have full (v : V) : b v ≠ none := fun hv => empty ⟨v, hv⟩
      refine ⟨full, fun v w hw e => ?_⟩
      cases hv : b v with
      | none => exact (full v hv).elim
      | some c => exact proper v w c hw hv (e.symm.trans hv)

/-- **Four-color winning strategy on every finite forest.**
Let $G$ be any finite acyclic simple graph, possibly disconnected or empty, with decidable
vertex equality. Initially all vertices are blank and there are four colors. Alice starts;
both players must color one blank vertex at a time, never matching a colored neighbor.
Bob wins immediately if some blank vertex has no legal color. Against all of Bob's legal
choices Alice can force a full proper coloring within $|V|$ moves, counting both players.

Source: Dunn, Larsen, Lindke, Retter and Toci, [arXiv:1410.5223v1](https://arxiv.org/abs/1410.5223v1),
20 October 2014, §2, Theorem 4, p. 3 (Faigle et al.). The alternating-play guarantee with
an auxiliary active set in each rooted component is proved here. -/
theorem four_colors_suffice (G : SimpleGraph V) (hf : G.IsAcyclic) :
    CanFinish (k := 4) G (Fintype.card V) true (fun _ => none) := by
  obtain ⟨p, r, hr, edge⟩ := rooting G hf
  apply force hr edge _ _ _ ∅
  · simp [Closed]
  · simp [Holds]
  · simp [Proper]
  · apply good_near
    simp [Good, kids]
  · simp [blanks]

/-- **The least winning palette of a finite forest has size at most four.**
For a finite acyclic simple graph with decidable vertex equality, consider the natural palette
sizes for which Alice forces a full proper coloring from the blank board. She moves first, both
players assign legal colors in alternation, and a blocked blank vertex wins for Bob. This set
has a least element no greater than four. The empty graph is allowed, as is a palette of size
zero in taking the minimum.

Source: Dunn, Larsen, Lindke, Retter and Toci, [arXiv:1410.5223v1](https://arxiv.org/abs/1410.5223v1),
20 October 2014, §1, p. 1 and §2, Theorem 4, p. 3, credited there to Faigle et al. -/
theorem least_winning_palette_le_four (G : SimpleGraph V) (hf : G.IsAcyclic) :
    ∃ k ≤ 4, IsLeast {t : ℕ | CanFinish (k := t) G (Fintype.card V) true (fun _ => none)} k := by
  let S := {t : ℕ | CanFinish (k := t) G (Fintype.card V) true (fun _ => none)}
  have h4 : 4 ∈ S := four_colors_suffice G hf
  exact ⟨sInf S, Nat.sInf_le h4, Nat.sInf_mem ⟨4, h4⟩, fun _ h => Nat.sInf_le h⟩

end MathlibExt.GameTheory.ForestColoring
