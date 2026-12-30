/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LeafPowerRecognitionDefs
import MathlibExt.Combinatorics.SimpleGraph.TreeMetric
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.List.Dedup
import Mathlib.Data.Rat.Lemmas

/-!
# LEAF POWER RECOGNITION belongs to NP

The proof of `leafPowerRecognition_mem_NP` uses a table of common ancestor depths for the
vertices incident to edges. It reconstructs a tree from the table and adds the isolated
vertices separately. A rational linear feasibility bound gives small integer depths that
preserve the relevant comparisons. The verifier checks the table using polynomial-time
operations on encoded lists and binary natural numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition

open SimpleGraph

/-- Depths of the common ancestors of pairs of labelled leaves. -/
private structure Levels (X : Type) where
  depth : X → X → ℕ
  symm : ∀ x y, depth x y = depth y x
  branch : ∀ x y z, min (depth x y) (depth y z) ≤ depth x z
  terminal : ∀ x y, x ≠ y → depth x y < depth x x

private theorem Levels.le_self {X : Type} (D : Levels X) (x y : X) :
    D.depth x y ≤ D.depth x x := by
  by_cases h : x = y
  · simp [h]
  · exact (D.terminal x y h).le

private def Levels.cluster {X : Type} (D : Levels X) (x : X) (k : ℕ) : Set X :=
  {y | k ≤ D.depth x y}

private theorem Levels.cluster_eq {X : Type} (D : Levels X) {x y : X} {k : ℕ}
    (hy : k ≤ D.depth x y) :
    D.cluster x k = D.cluster y k := by
  ext z
  change k ≤ D.depth x z ↔ k ≤ D.depth y z
  have hxy : k ≤ D.depth y x := D.symm x y ▸ hy
  exact ⟨fun h => (le_min hxy h).trans (D.branch y x z),
    fun h => (le_min hy h).trans (D.branch x y z)⟩

private abbrev Levels.Vertex {X : Type} (D : Levels X) :=
  {p : ℕ × Set X // ∃ x, p.1 ≤ D.depth x x ∧ p.2 = D.cluster x p.1}

private def Levels.point {X : Type} (D : Levels X) (x : X) (k : ℕ)
    (hk : k ≤ D.depth x x) : D.Vertex :=
  ⟨(k, D.cluster x k), x, hk, rfl⟩

private theorem Levels.point_eq {X : Type} (D : Levels X) {x y : X} {k l : ℕ}
    {hk : k ≤ D.depth x x} {hl : l ≤ D.depth y y} :
    D.point x k hk = D.point y l hl ↔ k = l ∧ k ≤ D.depth x y := by
  constructor
  · intro h
    have hkl : k = l := congrArg (fun p : D.Vertex => p.val.1) h
    subst l
    have hs := congrArg (fun p : D.Vertex => p.val.2) h
    refine ⟨rfl, ?_⟩
    change y ∈ (D.point x k hk).val.2
    rw [hs]
    exact hl
  · rintro ⟨rfl, h⟩
    exact Subtype.ext (Prod.ext rfl (D.cluster_eq h))

private theorem Levels.vertex_exists {X : Type} (D : Levels X) (p : D.Vertex) :
    ∃ (x : X) (hk : p.val.1 ≤ D.depth x x), p = D.point x p.val.1 hk := by
  obtain ⟨x, hk, hp⟩ := p.property
  exact ⟨x, hk, Subtype.ext (Prod.ext rfl hp)⟩

private instance Levels.instFiniteVertex {X : Type} [Finite X] (D : Levels X) :
    Finite D.Vertex := by
  classical
  let instFintypeLabels := Fintype.ofFinite X
  apply Finite.of_surjective
    (fun p : Σ x : X, Fin (D.depth x x + 1) => D.point p.1 p.2 (by omega))
  intro p
  obtain ⟨x, hk, he⟩ := D.vertex_exists p
  exact ⟨⟨x, ⟨p.val.1, by omega⟩⟩, he.symm⟩

/-- Each labelled branch contributes a chain, with common prefixes identified by their clusters. -/
private def Levels.Down {X : Type} (D : Levels X) (p q : D.Vertex) : Prop :=
  ∃ (x : X) (k : ℕ) (hk : k + 1 ≤ D.depth x x),
    p = D.point x (k + 1) hk ∧ q = D.point x k (Nat.le_of_succ_le hk)

private def Levels.graph {X : Type} (D : Levels X) : SimpleGraph D.Vertex :=
  SimpleGraph.fromRel D.Down

private theorem Levels.down_height {X : Type} (D : Levels X) {p q : D.Vertex}
    (h : D.Down p q) : q.val.1 + 1 = p.val.1 := by
  obtain ⟨x, k, hk, rfl, rfl⟩ := h
  rfl

private theorem Levels.down_adj {X : Type} (D : Levels X) {p q : D.Vertex}
    (h : D.Down p q) : D.graph.Adj p q := by
  have hh := D.down_height h
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by intro e; rw [e] at hh; omega, Or.inl h⟩

private theorem Levels.down_unique {X : Type} (D : Levels X) {p q r : D.Vertex}
    (hq : D.Down p q) (hr : D.Down p r) : q = r := by
  obtain ⟨x, k, hk, hpx, rfl⟩ := hq
  obtain ⟨y, l, hl, hpy, rfl⟩ := hr
  obtain ⟨he, hxy⟩ := (D.point_eq).mp (hpx.symm.trans hpy)
  exact D.point_eq.mpr ⟨by omega, by omega⟩

private theorem Levels.walk_down {X : Type} (D : Levels X) (x : X) (k l : ℕ)
    (hkl : k ≤ l) (hl : l ≤ D.depth x x) :
    ∃ w : D.graph.Walk (D.point x l hl) (D.point x k (hkl.trans hl)),
      w.length = l - k := by
  induction l with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    exact ⟨.nil, by simp⟩
  | succ l ih =>
    by_cases e : k = l + 1
    · subst k
      exact ⟨.nil, by simp⟩
    · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
      exact ⟨.cons (D.down_adj ⟨x, l, hl, rfl, rfl⟩) w, by
        simp only [Walk.length_cons, hw]; omega⟩

private theorem Levels.tree {X : Type} [Finite X] (D : Levels X) (r : X) :
    D.graph.IsTree := by
  classical
  let instFintypeVertex := Fintype.ofFinite D.Vertex
  let root := D.point r 0 (Nat.zero_le _)
  have hr : ∀ p : D.Vertex, p.val.1 = 0 → p = root := by
    intro p h
    obtain ⟨x, hk, he⟩ := D.vertex_exists p
    exact he.trans (D.point_eq.mpr ⟨h, by omega⟩)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨root, fun p => ?_⟩
    obtain ⟨x, hk, he⟩ := D.vertex_exists p
    obtain ⟨w, _⟩ := D.walk_down x 0 p.val.1 (Nat.zero_le _) hk
    rw [he, ← hr (D.point x 0 (Nat.zero_le _)) rfl]
    exact w.reverse.reachable
  · let parent : D.Vertex → D.Vertex := fun p =>
      if h : ∃ q, D.Down p q then h.choose else root
    have hp : ∀ p, p ≠ root → D.Down p (parent p) := by
      intro p hne
      have hpos : 0 < p.val.1 := Nat.pos_of_ne_zero (fun h => hne (hr p h))
      obtain ⟨x, hk, he⟩ := D.vertex_exists p
      have hs : ∃ q, D.Down p q := by
        rw [he]
        generalize h : p.val.1 = l at hk hpos ⊢
        cases l with
        | zero => omega
        | succ k => exact ⟨D.point x k (by omega), x, k, hk, rfl, rfl⟩
      simpa only [parent, dite_eq_left hs] using hs.choose_spec
    have hn : ∀ {p q}, D.Down p q → p ≠ root := by
      intro p q h e
      have ht := D.down_height h
      rw [e] at ht
      change q.val.1 + 1 = 0 at ht
      omega
    have hc : D.graph.edgeFinset.card = (Finset.univ.erase root).card := by
      symm
      refine Finset.card_bij (fun p _ => s(p, parent p)) ?_ ?_ ?_
      · intro p h
        exact SimpleGraph.mem_edgeFinset.mpr
          (D.graph.mem_edgeSet.mpr (D.down_adj (hp p (Finset.ne_of_mem_erase h))))
      · intro p h q h' e
        rcases Sym2.eq_iff.mp e with h₁ | ⟨h₁, h₂⟩
        · exact h₁.1
        · have hp' := D.down_height (hp p (Finset.ne_of_mem_erase h))
          have hq' := D.down_height (hp q (Finset.ne_of_mem_erase h'))
          rw [h₂] at hp'
          rw [← h₁] at hq'
          omega
      · intro e he
        induction e using Sym2.ind with
        | _ p q =>
          have ha := (SimpleGraph.fromRel_adj _ _ _).mp
            (D.graph.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he))
          rcases ha.2 with hd | hd
          · exact ⟨p, by simp [hn hd], by rw [D.down_unique (hp p (hn hd)) hd]⟩
          · exact ⟨q, by simp [hn hd], by rw [D.down_unique (hp q (hn hd)) hd, Sym2.eq_swap]⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hc,
      Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ]
    have hpos : 0 < Fintype.card D.Vertex := Fintype.card_pos_iff.mpr ⟨root⟩
    omega

private def Levels.tip {X : Type} (D : Levels X) (x : X) :=
  D.point x (D.depth x x) le_rfl

private theorem Levels.tip_injective {X : Type} (D : Levels X) : Function.Injective D.tip := by
  intro x y h
  by_contra ne
  exact (D.terminal x y ne).not_ge (D.point_eq.mp h).2

private theorem Levels.leaves {X : Type} (D : Levels X) (r s : X)
    (hrs : D.depth r s = 0) (hr : 0 < D.depth r r) (hs : 0 < D.depth s s) (p : D.Vertex) :
    (D.graph.neighborSet p).Subsingleton ↔ p ∈ Set.range D.tip := by
  constructor
  · intro hp
    obtain ⟨x, hk, he⟩ := D.vertex_exists p
    by_cases htop : p.val.1 = D.depth x x
    · exact ⟨x, (D.point_eq.mpr ⟨htop.symm, le_rfl⟩).trans he.symm⟩
    · by_cases hz : p.val.1 = 0
      · have er : p = D.point r 0 (Nat.zero_le _) :=
          he.trans (D.point_eq.mpr ⟨hz, by omega⟩)
        have es : p = D.point s 0 (Nat.zero_le _) :=
          he.trans (D.point_eq.mpr ⟨hz, by omega⟩)
        have ur : D.graph.Adj p (D.point r 1 hr) :=
          er ▸ (D.down_adj ⟨r, 0, hr, rfl, rfl⟩).symm
        have us : D.graph.Adj p (D.point s 1 hs) :=
          es ▸ (D.down_adj ⟨s, 0, hs, rfl, rfl⟩).symm
        have h := (D.point_eq.mp (hp ur us)).2
        omega
      · obtain ⟨k, hk'⟩ : ∃ k, p.val.1 = k + 1 := ⟨p.val.1 - 1, by omega⟩
        have hd : D.Down p (D.point x k (by omega)) :=
          ⟨x, k, by omega, he.trans (D.point_eq.mpr ⟨hk', by omega⟩), rfl⟩
        have hu : D.Down (D.point x (p.val.1 + 1) (by omega)) p :=
          ⟨x, p.val.1, by omega, rfl, he⟩
        have e := congrArg (fun z : D.Vertex => z.val.1)
          (hp (D.down_adj hd) (D.down_adj hu).symm)
        change k = p.val.1 + 1 at e
        omega
  · rintro ⟨x, rfl⟩
    have noChild : ∀ q, ¬D.Down q (D.tip x) := by
      rintro q ⟨y, k, hk, _, he⟩
      obtain ⟨hl, hxy⟩ := D.point_eq.mp he
      change D.depth x x = k at hl
      by_cases h : x = y
      · subst y; omega
      · have := D.terminal x y h
        omega
    intro a ha b hb
    exact D.down_unique (((SimpleGraph.fromRel_adj _ _ _).mp ha).2.resolve_right (noChild a))
      (((SimpleGraph.fromRel_adj _ _ _).mp hb).2.resolve_right (noChild b))

private noncomputable def Levels.separation {X : Type} (D : Levels X) (x : X) (p : D.Vertex) : ℕ :=
  D.depth x x + p.val.1 -
    2 * min p.val.1 (D.depth x p.property.choose)

private theorem Levels.separation_point {X : Type} (D : Levels X) (x y : X) (k : ℕ)
    (hk : k ≤ D.depth y y) :
    D.separation x (D.point y k hk) = D.depth x x + k - 2 * min k (D.depth x y) := by
  let p := D.point y k hk
  obtain ⟨hz, he⟩ := p.property.choose_spec
  have hp : p = D.point p.property.choose k hz := Subtype.ext (Prod.ext rfl he)
  have hy := (D.point_eq.mp hp).2
  have hmin : min k (D.depth x p.property.choose) = min k (D.depth x y) := by
    apply le_antisymm
    · exact le_min (min_le_left _ _)
        ((le_min (min_le_right _ _) ((min_le_left _ _).trans (by rwa [D.symm]))).trans
          (D.branch x p.property.choose y))
    · exact le_min (min_le_left _ _)
        ((le_min (min_le_right _ _) ((min_le_left _ _).trans hy)).trans
          (D.branch x y p.property.choose))
  change D.depth x x + k - 2 * min k (D.depth x p.property.choose) = _
  rw [hmin]

private theorem Levels.separation_step {X : Type} (D : Levels X) (x : X) {p q : D.Vertex}
    (h : D.Down p q) :
    D.separation x p ≤ D.separation x q + 1 ∧
      D.separation x q ≤ D.separation x p + 1 := by
  obtain ⟨y, k, hk, hp, hq⟩ := h
  rw [hp, hq, D.separation_point, D.separation_point]
  by_cases h : k < D.depth x y
  · rw [min_eq_left (by omega), min_eq_left h.le]
    omega
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    omega

private theorem Levels.separation_walk {X : Type} (D : Levels X) (x : X) {p q : D.Vertex}
    (w : D.graph.Walk p q) : D.separation x q ≤ D.separation x p + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have hstep := ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim
      (fun h => (D.separation_step x h).2) (fun h => (D.separation_step x h).1)
    simp only [Walk.length_cons]
    omega

private theorem Levels.dist_tip {X : Type} [Finite X] (D : Levels X) (x y : X) :
    D.graph.dist (D.tip x) (D.tip y) =
      D.depth x x + D.depth y y - 2 * D.depth x y := by
  have hx := D.le_self x y
  have hy := D.symm y x ▸ D.le_self y x
  obtain ⟨p, hp⟩ := D.walk_down x (D.depth x y) (D.depth x x) hx le_rfl
  obtain ⟨q, hq⟩ := D.walk_down y (D.depth x y) (D.depth y y) hy le_rfl
  have he : D.point x (D.depth x y) hx = D.point y (D.depth x y) hy :=
    D.point_eq.mpr ⟨rfl, le_rfl⟩
  have hu := (D.tree x).connected.dist_triangle (u := D.tip x)
    (v := D.point x (D.depth x y) hx) (w := D.tip y)
  have hle := SimpleGraph.dist_le p
  have hle' := SimpleGraph.dist_le q.reverse
  rw [Walk.length_reverse, hq, ← he] at hle'
  rw [hp] at hle
  obtain ⟨w, hw⟩ := (D.tree x).connected.exists_walk_length_eq_dist (D.tip x) (D.tip y)
  have hl := D.separation_walk x w
  rw [hw] at hl
  simp only [Levels.tip, D.separation_point, min_self, min_eq_right hy] at hl
  unfold Levels.tip at hu ⊢
  omega

open MathlibExt.Biology.Phylogenetics.Buneman (FourPointCondition IsTreeMetric)

private theorem dist_four_point {X : Type} [Finite X] {T : SimpleGraph X} (hT : T.IsTree) :
    FourPointCondition (fun u v => (T.dist u v : ℝ)) := by
  apply IsTreeMetric.fourPointCondition
  refine ⟨X, Fintype.ofFinite X, T, hT, fun _ => 1, id, fun _ _ => zero_lt_one, ?_⟩
  intro x y p hp
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x y
  have hqp := (hT.existsUnique_path x y).unique (q.isPath_of_length_eq_dist hq) hp
  subst q
  simp [← hq, Walk.length_edges]

private noncomputable def Levels.ofTree {X V : Type} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (f : X → V) : Levels X := by
  classical
  let d := fun x => T.dist r (f x)
  let g := fun x y => d x + d y - T.dist (f x) (f y)
  have hs : ∀ x y, g x y = g y x := by
    intro x y
    unfold g
    rw [T.dist_comm (u := f x), add_comm]
  have hl : ∀ x y, g x y ≤ 2 * d x := by
    intro x y
    have h := hT.connected.dist_triangle (u := r) (v := f x) (w := f y)
    change d y ≤ d x + T.dist (f x) (f y) at h
    dsimp [g]
    omega
  refine ⟨fun x y => if x = y then 2 * d x + 1 else g x y, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst y; rfl
    · simp [h, Ne.symm h, hs]
  · intro x y z
    by_cases hxy : x = y
    · subst y; simp only; exact min_le_right _ _
    by_cases hyz : y = z
    · subst z; simp only; exact min_le_left _ _
    by_cases hxz : x = z
    · subst z
      simp only [ite_true, ite_eq_right hxy, ite_eq_right hyz]
      exact (min_le_left _ _).trans (by have := hl x y; omega)
    simp only [ite_eq_right hxy, ite_eq_right hyz, ite_eq_right hxz]
    have h4 := dist_four_point hT (f x) (f z) r (f y)
    dsimp only at h4
    rw [T.dist_comm (u := f x) (v := r), T.dist_comm (u := f z) (v := r),
      T.dist_comm (u := f z) (v := f y)] at h4
    change (T.dist (f x) (f z) : ℝ) + (d y : ℝ) ≤
      max ((d x : ℝ) + T.dist (f y) (f z)) (T.dist (f x) (f y) + (d z : ℝ)) at h4
    rw [le_max_iff] at h4
    rcases h4 with h | h
    · have h' : T.dist (f x) (f z) + d y ≤ d x + T.dist (f y) (f z) := by exact_mod_cast h
      exact (min_le_right _ _).trans (by dsimp [g]; omega)
    · have h' : T.dist (f x) (f z) + d y ≤ T.dist (f x) (f y) + d z := by exact_mod_cast h
      exact (min_le_left _ _).trans (by dsimp [g]; omega)
  · intro x y h
    simp only [ite_eq_right h, ite_true]
    have := hl x y
    omega

private theorem Levels.ofTree_threshold {X V : Type} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (f : X → V) (θ : ℕ) {x y : X} (hne : x ≠ y) :
    let D := Levels.ofTree hT r f
    D.depth x x + D.depth y y ≤ 2 * D.depth x y + (2 * θ + 2) ↔
      T.dist (f x) (f y) ≤ θ := by
  classical
  have h := hT.connected.dist_triangle (u := f x) (v := r) (w := f y)
  rw [T.dist_comm (u := f x) (v := r)] at h
  simp only [Levels.ofTree, ite_true, ite_eq_right hne]
  omega

private theorem trivial_feasible (i : LeafPowerRecognitionInstance) (hi : i.1 ≤ 1) :
    LeafPowerRecognitionFeasible i := by
  have hunique : ∀ u v : Fin i.1, u = v := fun u v => Fin.ext (by omega)
  refine ⟨i.1, ⊥, id, 0, SimpleGraph.isAcyclic_bot, fun a b => ?_, Function.injective_id,
    fun x => ?_, fun u v huv => absurd (hunique u v) huv⟩
  · rw [hunique a b]
  · simp

private theorem Levels.feasible {i : LeafPowerRecognitionInstance} (D : Levels (Fin i.1))
    (r s : Fin i.1) (hrs : D.depth r s = 0) (hr : 0 < D.depth r r) (hs : 0 < D.depth s s)
    (θ : ℕ) (hθ : ∀ x y, x ≠ y →
      ((Graph i).Adj x y ↔ D.depth x x + D.depth y y ≤ 2 * D.depth x y + θ)) :
    LeafPowerRecognitionFeasible i := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin D.Vertex
  let U := D.graph.comap e.symm
  let iso : U ≃g D.graph := ⟨e.symm, Iff.rfl⟩
  have ht := iso.isTree_iff.mpr (D.tree r)
  refine ⟨m, U, e ∘ D.tip, θ, ht.isAcyclic, ht.connected.preconnected,
    e.injective.comp D.tip_injective, ?_, ?_⟩
  · intro a
    have he : (U.neighborSet a).Subsingleton ↔
        (D.graph.neighborSet (e.symm a)).Subsingleton := by
      constructor
      · intro h b hb c hc
        exact e.injective.eq_iff.mp (h (by simpa [U] using hb) (by simpa [U] using hc))
      · intro h b hb c hc
        exact e.symm.injective (h hb hc)
    rw [he, D.leaves r s hrs hr hs]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by simpa using congrArg e hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, by simp⟩
  · intro x y hxy
    rw [hθ x y hxy]
    have hd : U.dist (e (D.tip x)) (e (D.tip y)) = D.graph.dist (D.tip x) (D.tip y) := by
      exact iso.symm.dist_eq _ _
    change _ ↔ U.dist (e (D.tip x)) (e (D.tip y)) ≤ θ
    rw [hd, D.dist_tip]
    omega

private theorem Levels.feasible_of_threshold {i : LeafPowerRecognitionInstance}
    (D : Levels (Fin i.1)) (θ : ℕ) (hθ : ∀ x y, x ≠ y →
      ((Graph i).Adj x y ↔ D.depth x x + D.depth y y ≤ 2 * D.depth x y + θ)) :
    LeafPowerRecognitionFeasible i := by
  classical
  by_cases hn : i.1 ≤ 1
  · exact trivial_feasible i hn
  let P := {p : Fin i.1 × Fin i.1 // p.1 ≠ p.2}
  have instNonemptyLabels : Nonempty P :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset P)
    (fun p => D.depth p.val.1 p.val.2) Finset.univ_nonempty
  let z := D.depth p.val.1 p.val.2
  have hl : ∀ x y, z ≤ D.depth x y := by
    intro x y
    by_cases he : x = y
    · subst y
      by_cases hx : x = p.val.1
      · rw [hx]; exact D.le_self _ _
      · exact (hp ⟨(x, p.val.1), hx⟩ (Finset.mem_univ _)).trans (D.le_self _ _)
    · exact hp ⟨(x, y), he⟩ (Finset.mem_univ _)
  let E : Levels (Fin i.1) := ⟨fun x y => D.depth x y - z,
    fun x y => by rw [D.symm x y],
    fun x y w => by have := D.branch x y w; omega,
    fun x y h => by have := D.terminal x y h; have := hl x y; omega⟩
  have hz : E.depth p.val.1 p.val.2 = 0 := Nat.sub_self _
  have h₁ := E.terminal _ _ p.property
  have h₂ := E.terminal _ _ p.property.symm
  rw [hz] at h₁
  rw [E.symm, hz] at h₂
  refine E.feasible p.val.1 p.val.2 hz h₁ h₂ θ ?_
  intro x y h
  rw [hθ x y h]
  dsimp [E]
  have := hl x x
  have := hl y y
  have := hl x y
  omega

open scoped BigOperators Matrix

private abbrev Terms (ι : Type) := Fin 3 → Option ι

private def value {ι R : Type} [AddCommMonoid R] (x : ι → R) (t : Terms ι) : R :=
  ∑ k, (t k).elim 0 x

private def coeff {ι : Type} [DecidableEq ι] (t : Terms ι) (j : ι) : ℤ :=
  ∑ k, if t k = some j then 1 else 0

private theorem coeff_nonneg_le {ι : Type} [DecidableEq ι] (t : Terms ι) (j : ι) :
    0 ≤ coeff t j ∧ coeff t j ≤ 3 := by
  simp only [coeff, Fin.sum_univ_three]
  split_ifs <;> omega

private theorem sum_coeff {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (z : ι → R) (t : Terms ι) :
    ∑ j, (coeff t j : R) * z j = value z t := by
  simp only [coeff, value, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  cases h : t k with
  | none => simp
  | some j =>
    simp only [Option.some.injEq, Option.elim, apply_ite (Int.cast : ℤ → R),
      Int.cast_one, Int.cast_zero, ite_mul, zero_mul, one_mul]
    simp

private def bitBound {R : Type} [Semiring R] (n : R) : R :=
  (n + 1) * (n + 2 * (n + 1) ^ 6 + 4) ^ 2 + 1

private theorem short_orders {ι : Type} [Fintype ι] (x : ι → ℕ) :
    ∃ y : ι → ℕ, (∀ j, (y j).size ≤ bitBound (Fintype.card ι)) ∧
      ∀ l r : Terms ι, (value y l ≤ value y r ↔ value x l ≤ value x r) := by
  classical
  let Row := {p : Terms ι × Terms ι // value x p.1 ≤ value x p.2}
  let A : Matrix Row (ι ⊕ Row) ℤ := fun p j =>
    j.elim (fun j => coeff p.val.2 j - coeff p.val.1 j) (fun q => if p = q then -1 else 0)
  let b : Row → ℤ := fun p => if value x p.val.1 < value x p.val.2 then 1 else 0
  have horiginal : ∀ p : Row,
      0 ≤ (↑(value x p.val.2) : ℤ) - ↑(value x p.val.1) - b p := by
    intro p
    have hp := p.property
    dsimp [b]
    split_ifs <;> omega
  have hA : ∀ p j, |A p j| ≤ (2 : ℤ)^2 := by
    intro p j
    cases j with
    | inl j =>
      have h₁ := coeff_nonneg_le p.val.1 j
      have h₂ := coeff_nonneg_le p.val.2 j
      change |coeff p.val.2 j - coeff p.val.1 j| ≤ _
      rw [abs_le]
      norm_num
      omega
    | inr q =>
      change |if p = q then (-1 : ℤ) else 0| ≤ _
      split_ifs <;> norm_num
  have hb : ∀ p, |b p| ≤ (2 : ℤ)^2 := by
    intro p
    dsimp [b]
    split_ifs <;> norm_num
  have hrow {R : Type} [CommRing R] (v : ι ⊕ Row → R) (p : Row) :
      ((A.map (Int.cast : ℤ → R)) *ᵥ v) p =
          value (v ∘ Sum.inl) p.val.2 - value (v ∘ Sum.inl) p.val.1 - v (.inr p) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    change (∑ j : ι, (↑(coeff p.val.2 j - coeff p.val.1 j) : R) * v (.inl j)) +
      (∑ s : Row, (↑(if p = s then (-1 : ℤ) else 0) : R) * v (.inr s)) = _
    rw [← sum_coeff, ← sum_coeff]
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Function.comp_apply,
      apply_ite (Int.cast : ℤ → R), Int.cast_neg, Int.cast_one, Int.cast_zero,
      ite_mul, neg_mul, one_mul, zero_mul]
    simp [sub_eq_add_neg]
  let v : ι ⊕ Row → ℝ := Sum.elim (fun j => (x j : ℝ))
    (fun p => (↑((↑(value x p.val.2) : ℤ) - ↑(value x p.val.1) - b p) : ℝ))
  have hv : 0 ≤ v := by
    intro j
    cases j with
    | inl j => exact Nat.cast_nonneg _
    | inr p =>
      change (0 : ℝ) ≤ ↑((↑(value x p.val.2) : ℤ) - ↑(value x p.val.1) - b p)
      exact_mod_cast horiginal p
  have hAv : (A.map (Int.cast : ℤ → ℝ)) *ᵥ v = fun p => (b p : ℝ) := by
    funext p
    rw [hrow]
    have hcast (t : Terms ι) : value (v ∘ Sum.inl) t = (↑(value x t) : ℝ) := by
      simp only [value, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      cases t k <;> simp [v]
    rw [hcast, hcast]
    simp only [v, Sum.elim_inr, Int.cast_sub, Int.cast_natCast]
    ring
  obtain ⟨q, hq, hAq, hsize⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A b 2 hA hb hv hAv
  let N := Fintype.card ι
  let K := (N + 2 * (N + 1) ^ 6 + 4) ^ 2
  have hRows : Fintype.card Row ≤ (N + 1) ^ 6 := by
    have h := Fintype.card_le_of_injective (Subtype.val : Row → Terms ι × Terms ι)
      Subtype.val_injective
    apply h.trans
    simp only [Terms, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin, N, ← pow_add]
    exact le_rfl
  have hK : ∀ j, (q j).num.natAbs.size ≤ K ∧ (q j).den.size ≤ K := by
    intro j
    have hk : (Fintype.card (ι ⊕ Row) + Fintype.card Row + 2 + 2) ^ 2 ≤ K := by
      rw [Fintype.card_sum]
      apply Nat.pow_le_pow_left
      dsimp [N] at hRows ⊢
      omega
    exact ⟨(hsize j).1.trans hk, (hsize j).2.trans hk⟩
  let d : ℕ := ∏ j : ι, (q (.inl j)).den
  have hd : 0 < d := Finset.prod_pos fun j _ => Rat.den_pos _
  have hdvd (j : ι) : (q (.inl j)).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let y : ι → ℕ := fun j => (d / (q (.inl j)).den) * (q (.inl j)).num.natAbs
  have hy (j : ι) : (y j : ℚ) = (d : ℚ) * q (.inl j) := by
    have he := Nat.div_mul_cancel (hdvd j)
    have he' : (d / (q (.inl j)).den : ℕ) * ((q (.inl j)).den : ℚ) = (d : ℚ) := by
      exact_mod_cast he
    have hnum : ((q (.inl j)).num.natAbs : ℚ) = ((q (.inl j)).num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq (.inl j)))]
    dsimp [y]
    rw [Nat.cast_mul, hnum, ← he', mul_assoc, mul_comm
      (_ : ℚ) (q (.inl j)), Rat.mul_den_eq_num]
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hd' : d ≤ 2 ^ (K * N) := by
      rw [pow_mul]
      calc
        d ≤ ∏ _ : ι, 2 ^ K :=
          Finset.prod_le_prod (fun j _ => (Nat.size_le.mp (hK (.inl j)).2).le)
        _ = (2 ^ K) ^ N := by simp [N]
    have hnum : (q (.inl j)).num.natAbs ≤ 2 ^ K := (Nat.size_le.mp (hK (.inl j)).1).le
    apply Nat.size_le.mpr
    calc
      y j ≤ d * (q (.inl j)).num.natAbs := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ ≤ 2 ^ (K * N) * 2 ^ K := Nat.mul_le_mul hd' hnum
      _ = 2 ^ (K * N + K) := (pow_add _ _ _).symm
      _ < 2 ^ bitBound (Fintype.card ι) := by
        have he : bitBound (Fintype.card ι) = K * N + K + 1 := by
          unfold bitBound
          change (N + 1) * K + 1 = _
          rw [add_mul, one_mul, mul_comm N]
        rw [he]
        exact Nat.pow_lt_pow_succ (by decide)
  · intro l r
    have hcast (t : Terms ι) : (↑(value y t) : ℚ) = (d : ℚ) * value (q ∘ Sum.inl) t := by
      rw [value, value, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      cases t k with
      | none => simp
      | some j => simpa using hy j
    have hweak (p : Row) : value (q ∘ Sum.inl) p.val.1 ≤ value (q ∘ Sum.inl) p.val.2 := by
      have eq := congrFun hAq p
      rw [hrow] at eq
      have h0 : 0 ≤ b p := by dsimp [b]; split_ifs <;> omega
      have hb' : 0 ≤ (b p : ℚ) := by exact_mod_cast h0
      apply sub_nonneg.mp
      rw [sub_eq_iff_eq_add.mp eq]
      exact add_nonneg hb' (hq (.inr p))
    have hstrict (p : Row) (hp : value x p.val.1 < value x p.val.2) :
        value (q ∘ Sum.inl) p.val.1 < value (q ∘ Sum.inl) p.val.2 := by
      have eq := congrFun hAq p
      rw [hrow] at eq
      simp only [b, ite_eq_left hp, Int.cast_one] at eq
      apply sub_pos.mp
      rw [sub_eq_iff_eq_add.mp eq]
      exact add_pos_of_pos_of_nonneg zero_lt_one (hq (.inr p))
    have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
    constructor
    · contrapose!
      intro h
      have hh := hstrict ⟨(r, l), h.le⟩ h
      change value (q ∘ Sum.inl) r < value (q ∘ Sum.inl) l at hh
      have he := mul_lt_mul_of_pos_left hh hdq
      rw [← hcast r, ← hcast l] at he
      exact_mod_cast he
    · intro h
      have hh := hweak ⟨(l, r), h⟩
      change value (q ∘ Sum.inl) l ≤ value (q ∘ Sum.inl) r at hh
      have he := mul_le_mul_of_nonneg_left hh hdq.le
      rw [← hcast l, ← hcast r] at he
      exact_mod_cast he

private theorem complete_from_labels {i : LeafPowerRecognitionInstance}
    {X : Type} (f : X ↪ Fin i.1)
    (hc : ∀ u v, (Graph i).Adj u v → u ∈ Set.range f ∧ v ∈ Set.range f)
    (D : Levels X) (hD : ∀ x, 0 < D.depth x x) (θ : ℕ)
    (h : ∀ x y, x ≠ y → ((Graph i).Adj (f x) (f y) ↔
      D.depth x x + D.depth y y ≤ 2 * D.depth x y + θ)) :
    LeafPowerRecognitionFeasible i := by
  classical
  let g : Fin i.1 → Option X := fun u =>
    if h : u ∈ Set.range f then some h.choose else none
  have hg (u : Fin i.1) (x : X) : g u = some x ↔ f x = u := by
    by_cases hu : u ∈ Set.range f
    · simp only [g, dite_eq_left hu, Option.some.injEq]
      exact ⟨fun hx => hx ▸ hu.choose_spec,
        fun hx => f.injective (hu.choose_spec.trans hx.symm)⟩
    · simp only [g, dite_eq_right hu, reduceCtorEq, false_iff]
      exact fun hx => hu ⟨x, hx⟩
  let d : Fin i.1 → Fin i.1 → ℕ := fun u v =>
    match g u, g v with
    | some x, some y => D.depth x y
    | _, _ => if u = v then θ + 1 else 0
  have dig {u v : Fin i.1} (he : g u = g v) (hu : g u ≠ none) : u = v := by
    cases hu' : g u with
    | none => exact (hu hu').elim
    | some x => exact ((hg u x).mp hu').symm.trans ((hg v x).mp (he.symm.trans hu'))
  have ds : ∀ u v, d u v = d v u := by
    intro u v
    cases hu : g u <;> cases hv : g v <;> simp [d, hu, hv, eq_comm, D.symm]
  have db : ∀ u v w, min (d u v) (d v w) ≤ d u w := by
    intro u v w
    rcases eq_or_ne u v with rfl | huv
    · exact min_le_right _ _
    rcases eq_or_ne v w with rfl | hvw
    · exact min_le_left _ _
    cases hu : g u <;> cases hv : g v <;> cases hw : g w <;>
      simp [d, hu, hv, hw, huv, hvw, D.branch]
  have dt : ∀ u v, u ≠ v → d u v < d u u := by
    intro u v huv
    cases hu : g u with
    | none => simp [d, hu, huv]
    | some x =>
      cases hv : g v with
      | none => simpa [d, hu, hv, huv] using hD x
      | some y =>
        have hxy : x ≠ y := by
          intro eq
          subst y
          exact huv (dig (hu.trans hv.symm) (by simp [hu]))
        simpa [d, hu, hv] using D.terminal x y hxy
  apply (Levels.mk d ds db dt).feasible_of_threshold θ
  intro u v hne
  change (Graph i).Adj u v ↔ d u u + d v v ≤ 2 * d u v + θ
  have hnone (u : Fin i.1) : g u = none → u ∉ Set.range f := by
    rintro he ⟨x, hx⟩
    have ht := (hg u x).mpr hx
    simp [he] at ht
  cases hu : g u <;> cases hv : g v
  · have hn : ¬(Graph i).Adj u v := fun h => hnone u hu (hc u v h).1
    simp [d, hu, hv, hne, hn]
    omega
  · have hn : ¬(Graph i).Adj u v := fun h => hnone u hu (hc u v h).1
    simp [d, hu, hv, hne, hn]
    omega
  · have hn : ¬(Graph i).Adj u v := fun h => hnone v hv (hc u v h).2
    simp [d, hu, hv, hne, hn]
    omega
  · rename_i x y
    have hx := (hg u x).mp hu
    have hy := (hg v y).mp hv
    rw [← hx, ← hy] at hne ⊢
    have hxy : x ≠ y := fun e => hne (congrArg f e)
    simpa [d, hx, hy, hu, hv] using h x y hxy

private theorem short_levels {X : Type} [Fintype X] (D : Levels X) (θ : ℕ)
    (hD : ∀ x, 0 < D.depth x x) :
    ∃ (E : Levels X) (τ : ℕ), (∀ x, 0 < E.depth x x) ∧
      (∀ x y, (E.depth x y).size ≤ bitBound (Fintype.card X ^ 2 + 1)) ∧
      τ.size ≤ bitBound (Fintype.card X ^ 2 + 1) ∧
      ∀ x y, (E.depth x x + E.depth y y ≤ 2 * E.depth x y + τ ↔
        D.depth x x + D.depth y y ≤ 2 * D.depth x y + θ) := by
  classical
  let x : Option (X × X) → ℕ := fun z => z.elim θ (fun p => D.depth p.1 p.2)
  obtain ⟨y, hsize, horder⟩ := short_orders x
  have hc : Fintype.card (Option (X × X)) = Fintype.card X ^ 2 + 1 := by
    simp [pow_two]
  rw [hc] at hsize
  let a : X → X → Option (Option (X × X)) := fun u v => some (some (u, v))
  let sl (p : Option (Option (X × X))) : Terms (Option (X × X)) := ![p, none, none]
  have get (u v p q : X) :
      y (some (u, v)) ≤ y (some (p, q)) ↔ D.depth u v ≤ D.depth p q := by
    simpa [value, a, sl, x, Fin.sum_univ_three] using horder (sl (a u v)) (sl (a p q))
  have hpos (u : X) : 0 < y (some (u, u)) := by
    have h := horder (sl (a u u)) (sl none)
    simp [value, Fin.sum_univ_three, sl, a, x] at h
    have := hD u
    omega
  let E : Levels X := ⟨fun u v => y (some (u, v)),
    fun u v => le_antisymm ((get u v v u).mpr (D.symm u v).le)
      ((get v u u v).mpr (D.symm v u).le),
    fun u v w => by
      rcases min_le_iff.mp (D.branch u v w) with h | h
      · exact (min_le_left _ _).trans ((get u v u w).mpr h)
      · exact (min_le_right _ _).trans ((get v w u w).mpr h),
    fun u v huv => lt_of_not_ge (fun h => (D.terminal u v huv).not_ge ((get u u u v).mp h))⟩
  refine ⟨E, y none, hpos, fun u v => hsize _, hsize _, fun u v => ?_⟩
  simpa [value, Fin.sum_univ_three, E, a, x, two_mul] using
    horder (![a u u, a v v, none]) (![a u v, a u v, some none])

private def endpointLabels (es : List (ℕ × ℕ)) : List ℕ :=
  (es.flatMap fun e => [e.1, e.2]).dedup

private theorem endpoints_mem (es : List (ℕ × ℕ)) (a : ℕ) :
    a ∈ endpointLabels es ↔ ∃ e ∈ es, a = e.1 ∨ a = e.2 := by
  simp [endpointLabels, List.mem_flatMap]

private theorem endpointLabels_length (es : List (ℕ × ℕ)) :
    (endpointLabels es).length ≤ 2 * es.length := by
  unfold endpointLabels
  refine (List.dedup_sublist _).length_le.trans ?_
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

private def endpointEmbedding {i : LeafPowerRecognitionInstance} (hi : WellFormed i) :
    Fin (endpointLabels i.2).length ↪ Fin i.1 := by
  refine ⟨fun j => ⟨(endpointLabels i.2).get j, ?_⟩, ?_⟩
  · obtain ⟨e, he, h | h⟩ := (endpoints_mem _ _).mp (List.get_mem _ j)
    · exact h ▸ (hi.2 e he).1
    · exact h ▸ (hi.2 e he).2.1
  · intro j k h
    exact List.nodup_iff_injective_get.mp (List.nodup_dedup _) (congrArg Fin.val h)

private theorem graph_adj {i : LeafPowerRecognitionInstance} {u v : Fin i.1} (h : u ≠ v) :
    (Graph i).Adj u v ↔ (u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2 :=
  (SimpleGraph.fromRel_adj (fun x y : Fin i.1 =>
    ((x : ℕ), (y : ℕ)) ∈ i.2) u v).trans (and_iff_right h)

/-- A natural number for the threshold and a list of rows of natural-number depths. -/
private abbrev Certificate := ℕ × List (List ℕ)

private def entry (c : Certificate) (j k : ℕ) := (c.2.getD j []).getD k 0

private def Valid (i : LeafPowerRecognitionInstance) (c : Certificate) : Prop :=
  let labels := endpointLabels i.2
  let js := List.range labels.length
  let d := entry c
  WellFormed i ∧ ∀ j ∈ js, 0 < d j j ∧ ∀ k ∈ js,
    d j k = d k j ∧
      (j ≠ k → d j k < d j j ∧
        ((labels.getD j 0, labels.getD k 0) ∈ i.2 ∨ (labels.getD k 0, labels.getD j 0) ∈ i.2 ↔
          d j j + d k k ≤ 2 * d j k + c.1)) ∧
      ∀ l ∈ js, d j k ≤ d j l ∨ d k l ≤ d j l

private theorem valid_sound {i : LeafPowerRecognitionInstance} {c : Certificate}
    (h : Valid i c) : WellFormed i ∧ LeafPowerRecognitionFeasible i := by
  obtain ⟨hi, hd⟩ := h
  refine ⟨hi, ?_⟩
  let X := Fin (endpointLabels i.2).length
  let f := endpointEmbedding hi
  have hm (j : X) : j.val ∈ List.range (endpointLabels i.2).length := List.mem_range.mpr j.isLt
  have pair (j k : X) := (hd j (hm j)).2 k (hm k)
  let D : Levels X :=
    ⟨fun j k => entry c j k, fun j k => (pair j k).1,
      fun j k l => min_le_iff.mpr ((pair j k).2.2 l (hm l)),
      fun j k h => ((pair j k).2.1 (fun e => h (Fin.ext e))).1⟩
  refine complete_from_labels f ?_ D (fun j => (hd j (hm j)).1) c.1 ?_
  · intro u v huv
    have aux (a : Fin i.1) (ha : a.val ∈ endpointLabels i.2) : a ∈ Set.range f := by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
      exact ⟨j, Fin.ext hj⟩
    have both (a b : Fin i.1) (he : (a.val, b.val) ∈ i.2) : a ∈ Set.range f ∧ b ∈ Set.range f :=
      ⟨aux a ((endpoints_mem _ _).mpr ⟨_, he, Or.inl rfl⟩),
        aux b ((endpoints_mem _ _).mpr ⟨_, he, Or.inr rfl⟩)⟩
    exact ((graph_adj huv.ne).mp huv).elim (both u v) (fun he => (both v u he).symm)
  · intro j k hne
    have ht := ((pair j k).2.1 (fun e => hne (Fin.ext e))).2
    rw [List.getD_eq_get _ _ j, List.getD_eq_get _ _ k] at ht
    exact (graph_adj (f.injective.ne hne)).trans ht

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded

private def certificateBound {R : Type} [Semiring R] (n : R) : R :=
  let k := 2 * n
  let b := bitBound (k ^ 2 + 1)
  pairSize b (listSize k (listSize k b))

private theorem certificate_short {i : LeafPowerRecognitionInstance} (hi : WellFormed i)
    (hf : LeafPowerRecognitionFeasible i) :
    ∃ c : Certificate, Valid i c ∧
      (bitEncode c).length ≤ certificateBound (bitEncode i).length := by
  classical
  obtain ⟨m, T, f, θ, hac, hpre, _, _, hf⟩ := hf
  let labels := endpointLabels i.2
  let X := Fin labels.length
  let g := endpointEmbedding hi
  have build : ∃ (E : Levels X) (τ : ℕ), (∀ x, 0 < E.depth x x) ∧
      (∀ x y, (E.depth x y).size ≤ bitBound (labels.length ^ 2 + 1)) ∧
      τ.size ≤ bitBound (labels.length ^ 2 + 1) ∧
      ∀ x y, x ≠ y → ((Graph i).Adj (g x) (g y) ↔
        E.depth x x + E.depth y y ≤ 2 * E.depth x y + τ) := by
    cases isEmpty_or_nonempty X with
    | inl hX =>
      exact ⟨⟨fun _ _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x,
        fun x => isEmptyElim x⟩, 0, fun x => isEmptyElim x, fun x => isEmptyElim x,
        by simp, fun x => isEmptyElim x⟩
    | inr hX =>
      let r := f (g hX.some)
      have hT : T.IsTree := { preconnected := hpre, nonempty := ⟨r⟩, isAcyclic := hac }
      let D := Levels.ofTree hT r (f ∘ g)
      have hp (x : X) : 0 < D.depth x x := by simp [D, Levels.ofTree]
      obtain ⟨E, τ, he, hs, hτ, ha⟩ := short_levels D (2 * θ + 2) hp
      refine ⟨E, τ, he, by simpa [X] using hs, by simpa [X] using hτ,
        fun x y hne => ?_⟩
      refine (hf (g x) (g y) (g.injective.ne hne)).trans ?_
      refine (Levels.ofTree_threshold hT r (f ∘ g) θ hne).symm.trans ?_
      exact (ha x y).symm
  obtain ⟨E, τ, hp, hs, hτ, hadj⟩ := build
  let rows : List (List ℕ) := List.ofFn fun j : X => List.ofFn (E.depth j)
  let c : Certificate := (τ, rows)
  refine ⟨c, ⟨hi, ?_⟩, ?_⟩
  · have hentry (j k : X) : entry c j k = E.depth j k := by
      simp [entry, c, rows, j.isLt, k.isLt]
    intro j hj
    let x : X := ⟨j, List.mem_range.mp hj⟩
    refine ⟨hentry x x ▸ hp x, ?_⟩
    intro k hk
    let y : X := ⟨k, List.mem_range.mp hk⟩
    change entry c x y = entry c y x ∧ _
    rw [hentry x y, hentry y x]
    refine ⟨E.symm x y, ?_, ?_⟩
    · intro hne
      have hxy : x ≠ y := fun e => hne (congrArg Fin.val e)
      rw [hentry x x, hentry y y, List.getD_eq_get _ _ x, List.getD_eq_get _ _ y]
      exact ⟨E.terminal x y hxy, (graph_adj (g.injective.ne hxy)).symm.trans (hadj x y hxy)⟩
    · intro l hl
      let z : X := ⟨l, List.mem_range.mp hl⟩
      rw [hentry y z, hentry x z]
      exact min_le_iff.mp (E.branch x y z)
  · let k := 2 * (bitEncode i).length
    have hl : labels.length ≤ k := (endpointLabels_length _).trans (Nat.mul_le_mul_left _
      ((PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_snd_le i)))
    have hB : bitBound (labels.length ^ 2 + 1) ≤ bitBound (k ^ 2 + 1) := by
      unfold bitBound
      gcongr
    refine pair_bound ?_ (list_bound (List.length_ofFn.le.trans hl) ?_)
    · rw [BinaryNatEncoding.length_bitEncode]
      exact hτ.trans hB
    · intro row hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      apply list_bound (List.length_ofFn.le.trans hl)
      intro a ha
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact (hs j l).trans hB

private instance instDecidableValid (i : LeafPowerRecognitionInstance) (c : Certificate) :
    Decidable (Valid i c) := by
  unfold Valid WellFormed
  dsimp only
  infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem certCheck :
    PolyRaw (fun z : LeafPowerRecognitionInstance × Certificate => decide (Valid z.1 z.2)) := by
  have nd (l : List (ℕ × ℕ)) : decide l.Nodup = decide (l.dedup = l) :=
    decide_eq_decide.mpr List.dedup_eq_self.symm
  have imp (p q : Prop) [Decidable p] [Decidable q] :
      decide (p → q) = decide (¬p ∨ q) := decide_eq_decide.mpr imp_iff_not_or
  unfold instDecidableValid Valid WellFormed entry endpointLabels
  dsimp only [ne_eq]
  simp only [List.decide_forall_mem, Bool.decide_and, Bool.decide_or, decide_not, nd, imp,
    Bool.decide_iff_dist, Bool.beq_eq_decide_eq]
  fun_prop

/-- **LEAF POWER RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem leafPowerRecognition_mem_NP :
    leafPowerRecognitionDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hi := polyCanonical_prod hn (polyCanonical_list (polyCanonical_prod hn hn))
  have di := polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn))
  have hc : PolyCanonical Certificate :=
    polyCanonical_prod hn (polyCanonical_list (polyCanonical_list hn))
  have dc : PolyDecodable Certificate :=
    polyDecodable_prod dn (polyDecodable_list (polyDecodable_list dn))
  refine mem_NP_of_polyRaw hi di hc dc (P := fun i => WellFormed i ∧ LeafPowerRecognitionFeasible i)
    (fun x => ?_) certCheck (fun _ _ h => valid_sound (of_decide_eq_true h))
    (certificateBound Polynomial.X) (fun i hg => ?_)
  · cases hx : bitDecode (α := LeafPowerRecognitionInstance) x <;>
      simp [leafPowerRecognitionDec, hx]
  · simpa [certificateBound, bitBound, pairSize, listSize] using certificate_short hg.1 hg.2

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition
