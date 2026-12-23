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
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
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

/-- The list contains exactly the indices below `len`, in any order and with repeats allowed. -/
private def GoodIndex (len : ℕ) (js : List ℕ) : Prop :=
  (0 < len → 0 ∈ js) ∧ ∀ j ∈ js, j < len ∧ (j + 1 < len → j + 1 ∈ js)

private theorem goodIndex_iff {len : ℕ} {js : List ℕ} :
    GoodIndex len js ↔ ∀ j, j ∈ js ↔ j < len := by
  constructor
  · rintro ⟨h0, hs⟩ j
    refine ⟨fun h => (hs j h).1, ?_⟩
    induction j with
    | zero => exact h0
    | succ j ih => exact fun h => (hs j (ih (by omega))).2 h
  · intro h
    exact ⟨(h 0).mpr, fun j hj => ⟨(h j).mp hj, (h (j + 1)).mpr⟩⟩

/-- Edge indices, vertex labels, label indices, a threshold and common ancestor depths. -/
private abbrev Certificate := List ℕ × List ℕ × List ℕ × ℕ × List (List ℕ)

private abbrev VerifierInput := LeafPowerRecognitionInstance × Certificate

private def label (c : Certificate) (j : ℕ) := c.2.1.getD j 0

private def entry (c : Certificate) (j k : ℕ) := (c.2.2.2.2.getD j []).getD k 0

private def edge (i : LeafPowerRecognitionInstance) (j : ℕ) := i.2.getD j (0, 0)

private def EdgePresent (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∃ e ∈ es, (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)

private theorem edgePresent_iff (es : List (ℕ × ℕ)) (a b : ℕ) :
    EdgePresent es a b ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  constructor
  · rintro ⟨⟨u, v⟩, he, h | h⟩
    · rcases h with ⟨rfl, rfl⟩; exact Or.inl he
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem graph_adj {i : LeafPowerRecognitionInstance} {u v : Fin i.1} (h : u ≠ v) :
    (Graph i).Adj u v ↔ EdgePresent i.2 u v := by
  rw [edgePresent_iff]
  exact (SimpleGraph.fromRel_adj (fun x y : Fin i.1 =>
    ((x : ℕ), (y : ℕ)) ∈ i.2) u v).trans (and_iff_right h)

private def Covers (i : LeafPowerRecognitionInstance) (c : Certificate) : Prop :=
  ∀ e ∈ i.2, (∃ j ∈ c.2.2.1, label c j = e.1) ∧ (∃ j ∈ c.2.2.1, label c j = e.2)

private def ValidEdges (i : LeafPowerRecognitionInstance) (c : Certificate) : Prop :=
  (∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
    ∀ j ∈ c.1, ∀ k ∈ c.1, j ≠ k →
      edge i j ≠ edge i k ∧ edge i j ≠ (edge i k).swap

private def ValidLabels (i : LeafPowerRecognitionInstance) (c : Certificate) : Prop :=
  (∀ j ∈ c.2.2.1, label c j < i.1 ∧ 0 < entry c j j) ∧
    ∀ j ∈ c.2.2.1, ∀ k ∈ c.2.2.1, j ≠ k → label c j ≠ label c k

private def ValidLevels (i : LeafPowerRecognitionInstance) (c : Certificate) : Prop :=
  ∀ j ∈ c.2.2.1, ∀ k ∈ c.2.2.1,
    entry c j k = entry c k j ∧
      (j ≠ k → entry c j k < entry c j j ∧
        (EdgePresent i.2 (label c j) (label c k) ↔
          entry c j j + entry c k k ≤ entry c j k + entry c j k + c.2.2.2.1)) ∧
      ∀ l ∈ c.2.2.1, entry c j k ≤ entry c j l ∨ entry c k l ≤ entry c j l

private def Valid (i : LeafPowerRecognitionInstance) (c : Certificate) : Prop :=
  GoodIndex i.2.length c.1 ∧ GoodIndex c.2.1.length c.2.2.1 ∧
    ValidEdges i c ∧ Covers i c ∧ ValidLabels i c ∧ ValidLevels i c

private theorem ValidEdges.iff_wellFormed {i : LeafPowerRecognitionInstance} {c : Certificate}
    (hc : GoodIndex i.2.length c.1) : ValidEdges i c ↔ WellFormed i := by
  rw [goodIndex_iff] at hc
  have get (j : Fin i.2.length) : edge i j = i.2[j] := List.getD_eq_getElem _ _ _
  have occurs (e : (ℕ × ℕ)) (he : e ∈ i.2) : ∃ j : Fin i.2.length, edge i j = e := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨j, hj⟩, get ⟨j, hj⟩⟩
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨List.nodup_iff_injective_get.mpr ?_, fun e he => ?_⟩
    · intro j k he
      by_contra hne
      have hne' : (j : ℕ) ≠ k := fun e => hne (Fin.ext e)
      exact (h j ((hc j).mpr j.isLt) k ((hc k).mpr k.isLt) hne').1
        ((get j).trans (he.trans (get k).symm))
    · obtain ⟨ha, hb, hne⟩ := hr e he
      refine ⟨ha, hb, hne, fun hv => ?_⟩
      obtain ⟨j, hj⟩ := occurs e he
      obtain ⟨k, hk⟩ := occurs e.swap hv
      have hne' : (j : ℕ) ≠ k := by
        intro eq
        have hjk := Fin.ext (a := j) (b := k) eq
        rw [hjk, hk] at hj
        exact hne (congrArg Prod.snd hj)
      exact (h j ((hc j).mpr j.isLt) k ((hc k).mpr k.isLt) hne').2
        (by rw [hj, hk]; simp)
  · rintro ⟨hn, hr⟩
    refine ⟨fun e he => ⟨(hr e he).1, (hr e he).2.1, (hr e he).2.2.1⟩, ?_⟩
    intro j hj k hk hne
    let a : Fin i.2.length := ⟨j, (hc j).mp hj⟩
    let b : Fin i.2.length := ⟨k, (hc k).mp hk⟩
    have he := get a
    have hf := get b
    have hm : edge i j ∈ i.2 := he.symm ▸ List.getElem_mem a.isLt
    have hm' : edge i k ∈ i.2 := hf.symm ▸ List.getElem_mem b.isLt
    exact ⟨fun e => hne (congrArg Fin.val (List.nodup_iff_injective_get.mp hn
      (he.symm.trans (e.trans hf)))), fun e =>
        (hr _ hm').2.2.2 (by rw [e] at hm; exact hm)⟩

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

private theorem valid_sound {i : LeafPowerRecognitionInstance} {c : Certificate}
    (h : Valid i c) : WellFormed i ∧ LeafPowerRecognitionFeasible i := by
  obtain ⟨hi, hj, he, hc, hl, hd⟩ := h
  refine ⟨(ValidEdges.iff_wellFormed hi).mp he, ?_⟩
  have hm (j : Fin c.2.1.length) : (j : ℕ) ∈ c.2.2.1 :=
    ((goodIndex_iff.mp hj) j).mpr j.isLt
  let f : Fin c.2.1.length ↪ Fin i.1 :=
    ⟨fun j => ⟨label c j, (hl.1 j (hm j)).1⟩, by
      intro j k h
      by_contra hn
      exact hl.2 j (hm j) k (hm k) (fun h => hn (Fin.ext h)) (congrArg Fin.val h)⟩
  let D : Levels (Fin c.2.1.length) :=
    ⟨fun j k => entry c j k, fun j k => (hd j (hm j) k (hm k)).1,
      fun j k l => ((hd j (hm j) k (hm k)).2.2 l (hm l)).elim
        (fun h => (min_le_left _ _).trans h) (fun h => (min_le_right _ _).trans h),
      fun j k h => ((hd j (hm j) k (hm k)).2.1 (fun e => h (Fin.ext e))).1⟩
  refine complete_from_labels f ?_ D (fun j => (hl.1 j (hm j)).2) c.2.2.2.1 ?_
  · intro u v huv
    have h' := (edgePresent_iff _ _ _).mp ((graph_adj huv.ne).mp huv)
    have aux (a : Fin i.1) : (∃ j ∈ c.2.2.1, label c j = a) → a ∈ Set.range f := by
      rintro ⟨j, hj', e⟩
      exact ⟨⟨j, (goodIndex_iff.mp hj j).mp hj'⟩, Fin.ext e⟩
    rcases h' with h' | h'
    · exact ⟨aux u (hc _ h').1, aux v (hc _ h').2⟩
    · exact ⟨aux u (hc _ h').2, aux v (hc _ h').1⟩
  · intro j k hne
    have hf := graph_adj (i := i) (f.injective.ne hne)
    rw [two_mul]
    exact hf.trans (((hd j (hm j) k (hm k)).2.1 (fun e => hne (Fin.ext e))).2)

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

private theorem short_valid {i : LeafPowerRecognitionInstance} (hi : WellFormed i)
    (hf : LeafPowerRecognitionFeasible i) :
    ∃ c : Certificate, Valid i c ∧ c.1 = List.range i.2.length ∧ c.2.1 = endpointLabels i.2 ∧
      c.2.2.1 = List.range c.2.1.length ∧ c.2.2.2.2.length = c.2.1.length ∧
      (∀ row ∈ c.2.2.2.2, row.length = c.2.1.length ∧
        ∀ a ∈ row, a.size ≤ bitBound (c.2.1.length ^ 2 + 1)) ∧
      c.2.2.2.1.size ≤ bitBound (c.2.1.length ^ 2 + 1) := by
  classical
  obtain ⟨m, T, f, θ, hac, hpre, _, _, hf⟩ := hf
  let labels := endpointLabels i.2
  let X := Fin labels.length
  have hbounds (x : X) : labels[x.val] < i.1 := by
    obtain ⟨e, he, h | h⟩ := (endpoints_mem _ _).mp (List.getElem_mem x.isLt)
    · exact h ▸ (hi.2 e he).1
    · exact h ▸ (hi.2 e he).2.1
  let g : X → Fin i.1 := fun j => ⟨labels[j.val], hbounds j⟩
  have hg : Function.Injective g := by
    intro a b h
    exact List.nodup_iff_injective_get.mp (List.nodup_dedup _) (congrArg Fin.val h)
  have build : ∃ (E : Levels X) (τ : ℕ), (∀ x, 0 < E.depth x x) ∧
      (∀ x y, (E.depth x y).size ≤ bitBound (labels.length ^ 2 + 1)) ∧
      τ.size ≤ bitBound (labels.length ^ 2 + 1) ∧
      ∀ x y, x ≠ y → ((Graph i).Adj (g x) (g y) ↔
        E.depth x x + E.depth y y ≤ E.depth x y + E.depth x y + τ) := by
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
      refine (hf (g x) (g y) (hg.ne hne)).trans ?_
      refine (Levels.ofTree_threshold hT r (f ∘ g) θ hne).symm.trans ?_
      simpa only [D, two_mul] using (ha x y).symm
  obtain ⟨E, τ, hp, hs, hτ, hadj⟩ := build
  let rows : List (List ℕ) := List.ofFn fun j : X => List.ofFn (E.depth j)
  let c : Certificate := (List.range i.2.length, labels, List.range labels.length, τ, rows)
  refine ⟨c, ?_, rfl, rfl, rfl, by simp [c, rows, X], ?_, hτ⟩
  · have hj : GoodIndex labels.length (List.range labels.length) :=
      goodIndex_iff.mpr (fun _ => List.mem_range)
    have he : GoodIndex i.2.length (List.range i.2.length) :=
      goodIndex_iff.mpr (fun _ => List.mem_range)
    have hlabel (j : X) : label c j = (g j).val := List.getD_eq_getElem _ _ _
    have hentry (j k : X) : entry c j k = E.depth j k := by
      simp [entry, c, rows, j.isLt, k.isLt]
    refine ⟨he, hj, (ValidEdges.iff_wellFormed he).mpr hi, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro e he'
      have hh (a : ℕ) (ha : a ∈ labels) : ∃ j ∈ c.2.2.1, label c j = a := by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        exact ⟨j, List.mem_range.mpr hj, hlabel ⟨j, hj⟩⟩
      exact ⟨hh e.1 ((endpoints_mem _ _).mpr ⟨e, he', Or.inl rfl⟩),
        hh e.2 ((endpoints_mem _ _).mpr ⟨e, he', Or.inr rfl⟩)⟩
    · intro j hj
      let x : X := ⟨j, List.mem_range.mp hj⟩
      exact ⟨hlabel x ▸ (g x).isLt, hentry x x ▸ hp x⟩
    · intro j hj k hk hne
      let x : X := ⟨j, List.mem_range.mp hj⟩
      let y : X := ⟨k, List.mem_range.mp hk⟩
      rw [hlabel x, hlabel y]
      exact fun h => hne (congrArg Fin.val (hg (Fin.ext h)))
    · intro j hj k hk
      let x : X := ⟨j, List.mem_range.mp hj⟩
      let y : X := ⟨k, List.mem_range.mp hk⟩
      change entry c x y = entry c y x ∧ _
      rw [hentry x y, hentry y x]
      refine ⟨E.symm x y, ?_, ?_⟩
      · intro hne
        have hxy : x ≠ y := fun e => hne (congrArg Fin.val e)
        rw [hentry x x, hentry y y, hlabel x, hlabel y]
        exact ⟨E.terminal x y hxy, (graph_adj (hg.ne hxy)).symm.trans (hadj x y hxy)⟩
      · intro l hl
        let z : X := ⟨l, List.mem_range.mp hl⟩
        rw [hentry y z, hentry x z]
        exact min_le_iff.mp (E.branch x y z)
  · intro row hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨List.length_ofFn, fun a ha => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hs j k

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding (decoded_snd_list_length_le list_nat_encode_length_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)


/-- A polynomial-time operation on encoded fields, specified on decodable inputs. -/
private structure Read (α β : Type) [BitstringEncoding α] [BitstringEncoding β] (f : α → β) where
  run : (List Bool) → (List Bool)
  poly : IsPolyTime run
  spec : ∀ {s a}, bitDecode s = some a → bitDecode (run s) = some (f a)

/-- A polynomial-time test of a predicate on decodable inputs. -/
private structure Check (α : Type) [BitstringEncoding α] (P : α → Prop) where
  run : (List Bool) → Bool
  poly : IsPolyTime run
  spec : ∀ {s a}, bitDecode s = some a → (run s = true ↔ P a)

private theorem poly_bits_id : IsPolyTime (id : (List Bool) → (List Bool)) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def Read.self {α : Type} [BitstringEncoding α] : Read α α id :=
  ⟨id, poly_bits_id, id⟩

private def Read.first {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (a : Read α (β × γ) f) :
    Read α β (fun x => (f x).1) :=
  ⟨fun s => firstFrame (a.run s), a.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (a.spec h)).1⟩

private def Read.second {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (a : Read α (β × γ) f) :
    Read α γ (fun x => (f x).2) :=
  ⟨fun s => afterFrame (a.run s), a.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (a.spec h)).2⟩

private def Read.const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (b : β) :
    Read α β (fun _ => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private theorem nat_of_decode {s : (List Bool)} {a : ℕ} (h : bitDecode s = some a) :
    decodeNat s = a := Option.some.inj h

private def Read.add {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (a : Read α ℕ f) (b : Read α ℕ g) : Read α ℕ (fun x => f x + g x) :=
  ⟨fun s => encodeNat (decodeNat (a.run s) + decodeNat (b.run s)), polyEncodeAdd a.poly b.poly,
    fun h => by
      rw [nat_of_decode (a.spec h), nat_of_decode (b.spec h)]
      exact bitDecode_bitEncode _⟩

private def Read.getD {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {g : α → ℕ} (xs : Read α (List β) f) (j : Read α ℕ g) (d : β) :
    Read α β (fun x => (f x).getD (g x) d) :=
  ⟨fun s => if frameLt (j.run s) (xs.run s) then frameAt (j.run s) (xs.run s) else bitEncode d,
    polyIte (polyFrameLt j.poly xs.poly) (polyFrameAt j.poly xs.poly) (polyConst _),
    fun {s a} h => by
      have hnat := nat_of_decode (j.spec h)
      rw [frameLt_decode (xs.spec h), hnat]
      by_cases he : g a < (f a).length
      · have hh := frameAt_decode (xs.spec h) (by rwa [hnat])
        simpa [List.getD_eq_getElem, he, hnat] using hh
      · simp [he, List.getD]⟩

private def Check.lt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (a : Read α ℕ f) (b : Read α ℕ g) : Check α (fun x => f x < g x) :=
  ⟨fun s => decide (decodeNat (a.run s) < decodeNat (b.run s)), polyNatLt a.poly b.poly,
    fun h => by simp [nat_of_decode (a.spec h), nat_of_decode (b.spec h)]⟩

private def Check.eq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (a : Read α ℕ f) (b : Read α ℕ g) : Check α (fun x => f x = g x) :=
  ⟨fun s => decide (decodeNat (a.run s) = decodeNat (b.run s)), polyNatEq a.poly b.poly,
    fun h => by simp [nat_of_decode (a.spec h), nat_of_decode (b.spec h)]⟩

private def Check.bounded {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → ℕ} {g : α → List β} (j : Read α ℕ f) (xs : Read α (List β) g) :
    Check α (fun x => f x < (g x).length) :=
  ⟨fun s => frameLt (j.run s) (xs.run s), polyFrameLt j.poly xs.poly,
    fun h => by rw [frameLt_decode (xs.spec h), nat_of_decode (j.spec h), decide_eq_true_eq]⟩

private def Check.congr {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check α P) (h : ∀ a, P a ↔ Q a) : Check α Q :=
  ⟨p.run, p.poly, fun hs => (p.spec hs).trans (h _)⟩

private def Check.and {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check α P) (q : Check α Q) : Check α (fun x => P x ∧ Q x) :=
  ⟨fun s => p.run s && q.run s, combine Bool.and p.poly q.poly,
    fun h => by simp [p.spec h, q.spec h]⟩

private def Check.or {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check α P) (q : Check α Q) : Check α (fun x => P x ∨ Q x) :=
  ⟨fun s => p.run s || q.run s, combine Bool.or p.poly q.poly,
    fun h => by simp [p.spec h, q.spec h]⟩

private def Check.not {α : Type} [BitstringEncoding α] {P : α → Prop}
    (p : Check α P) : Check α (fun x => ¬P x) :=
  ⟨fun s => !(p.run s), polyNotB p.poly, fun h => by
    rw [← p.spec h]
    cases p.run _ <;> decide⟩

private def Check.le {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (a : Read α ℕ f) (b : Read α ℕ g) : Check α (fun x => f x ≤ g x) :=
  (Check.lt b a).not.congr fun _ => not_lt

private def Check.imp {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check α P) (q : Check α Q) : Check α (fun x => P x → Q x) :=
  (p.not.or q).congr fun _ => by classical tauto

private def Check.iff {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check α P) (q : Check α Q) : Check α (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s t : (List Bool)} {a : α} {b : β} (h : bitDecode s = some a) (h' : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [undelimit_delimit, h, h']

private def Read.all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {P : α × β → Prop} (xs : Read α (List β) f)
    (p : Check (α × β) P) : Check α (fun x => ∀ a ∈ f x, P (x, a)) := by
  let test : (List Bool) → (List Bool) → Bool := fun s b => p.run (delimit s ++ b)
  refine ⟨fun s => allF test s (xs.run s), ?_, ?_⟩
  · exact polyAllF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp p.poly)
      poly_bits_id xs.poly
  · intro s a h
    classical
    rw [allF_decode (xs.spec h) (Q := fun b => decide (P (a, b))), List.all_eq_true]
    · simp
    · intro b y hb
      exact Bool.eq_iff_iff.mpr (by simpa [test] using p.spec (decode_pack h hb))

private def Read.any {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {P : α × β → Prop} (xs : Read α (List β) f)
    (p : Check (α × β) P) : Check α (fun x => ∃ a ∈ f x, P (x, a)) :=
  (xs.all p.not).not.congr fun _ => by push Not; rfl

private def check_index {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {g : α → List ℕ} (xs : Read α (List β) f) (js : Read α (List ℕ) g) :
    Check α (fun a => GoodIndex (f a).length (g a)) := by
  let p : Read (α × ℕ) (α × ℕ) id := Read.self
  let q : Read ((α × ℕ) × ℕ) ((α × ℕ) × ℕ) id := Read.self
  let read_under {δ : Type} [BitstringEncoding δ] {h : α → δ} (r : Read α δ h) :
      Read (α × ℕ) δ (fun a => h a.1) :=
    ⟨fun s => r.run (firstFrame s), polyFirstFrame.comp r.poly,
      fun h => r.spec (decode_pair_fields h).1⟩
  let j := p.second
  let next := j.add (Read.const 1)
  let base := (Check.bounded (Read.const 0) xs).imp (js.any (Check.eq j (Read.const 0)))
  let step := (Check.bounded next (read_under xs)).imp
    ((read_under js).any (Check.eq q.second (q.first.second.add (Read.const 1))))
  refine (base.and (js.all ((Check.bounded j (read_under xs)).and step))).congr ?_
  intro a
  simp [GoodIndex]

private def Read.under {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → γ} (r : Read α γ f) :
    Read (α × β) γ (fun a => f a.1) :=
  ⟨fun s => r.run (firstFrame s), polyFirstFrame.comp r.poly, fun h => r.spec
    (decode_pair_fields h).1⟩

private def Read.label {α : Type} [BitstringEncoding α] {f : α → Certificate} {g : α → ℕ}
    (c : Read α Certificate f) (j : Read α ℕ g) : Read α ℕ (fun a => label (f a) (g a)) :=
  c.second.first.getD j 0

private def Read.entry {α : Type} [BitstringEncoding α] {f : α → Certificate} {g h : α → ℕ}
    (c : Read α Certificate f) (j : Read α ℕ g) (k : Read α ℕ h) :
    Read α ℕ (fun a => entry (f a) (g a) (h a)) :=
  (c.second.second.second.second.getD j []).getD k 0

private def Check.edgePresent {α : Type} [BitstringEncoding α]
    {f : α → List (ℕ × ℕ)} {g h : α → ℕ} (es : Read α (List (ℕ × ℕ)) f)
    (a : Read α ℕ g) (b : Read α ℕ h) : Check α (fun x => EdgePresent (f x) (g x) (h x)) := by
  let e : Read (α × (ℕ × ℕ)) (ℕ × ℕ) Prod.snd := Read.self.second
  exact es.any (((Check.eq e.first a.under).and (Check.eq e.second b.under)).or
    ((Check.eq e.first b.under).and (Check.eq e.second a.under)))


private def check_edges : Check VerifierInput (fun a => ValidEdges a.1 a.2) := by
  let s := Read.self (α := VerifierInput)
  let a := Read.self (α := VerifierInput × (ℕ × ℕ))
  let b := Read.self (α := ((VerifierInput × ℕ) × ℕ))
  let x := b.first.first.first.second.getD b.first.second (0, 0)
  let y := b.first.first.first.second.getD b.second (0, 0)
  refine ((s.first.second.all
      (((Check.lt a.second.first a.first.first.first).and
        ((Check.lt a.second.second a.first.first.first).and
          (Check.eq a.second.first a.second.second).not)))).and
    (s.second.first.all (s.second.first.under.all
      ((Check.eq b.first.second b.second).not.imp
        (((Check.eq x.first y.first).and (Check.eq x.second y.second)).not.and
          (((Check.eq x.first y.second).and (Check.eq x.second y.first)).not)))))).congr ?_
  intro a
  simp [ValidEdges, edge, Prod.ext_iff]

private def check_cover : Check VerifierInput (fun a => Covers a.1 a.2) := by
  let s := Read.self (α := VerifierInput)
  let b := Read.self (α := (VerifierInput × (ℕ × ℕ)) × ℕ)
  let js : Read (VerifierInput × (ℕ × ℕ)) (List ℕ) (fun a => a.1.2.2.2.1) :=
    s.second.second.second.first.under
  let key := b.first.first.second.label b.second
  exact s.first.second.all
    ((js.any (Check.eq key b.first.second.first)).and
     (js.any (Check.eq key b.first.second.second)))

private def check_labels : Check VerifierInput (fun a => ValidLabels a.1 a.2) := by
  let s := Read.self (α := VerifierInput)
  let js := s.second.second.second.first
  let a := Read.self (α := (VerifierInput × ℕ))
  let b := Read.self (α := ((VerifierInput × ℕ) × ℕ))
  let c := a.first.second
  let d := b.first.first.second
  exact (js.all ((Check.lt (c.label a.second) a.first.first.first).and
    (Check.lt (Read.const 0) (c.entry a.second a.second)))).and
    (js.all (js.under.all
      ((Check.eq b.first.second b.second).not.imp
        (Check.eq (d.label b.first.second) (d.label b.second)).not)))

private def check_levels : Check VerifierInput (fun a => ValidLevels a.1 a.2) := by
  let js := (Read.self (α := VerifierInput)).second.second.second.first
  let b := Read.self (α := ((VerifierInput × ℕ) × ℕ))
  let t := Read.self (α := (((VerifierInput × ℕ) × ℕ) × ℕ))
  let c := b.first.first.second
  let j := b.first.second
  let k := b.second
  let v := c.entry j k
  let uj := c.entry j j
  let uk := c.entry k k
  let θ := c.second.second.second.first
  let es := b.first.first.first.second
  let z := t.first.first.first.second
  let x := t.first.first.second
  let y := t.first.second
  let w := t.second
  let adj := (Check.edgePresent es (c.label j) (c.label k)).iff
    (Check.le (uj.add uk) ((v.add v).add θ))
  let pair := (Check.eq j k).not.imp ((Check.lt v uj).and adj)
  let triple := (js.under.under).all ((Check.le (z.entry x y) (z.entry x w)).or
    (Check.le (z.entry y w) (z.entry x w)))
  exact js.all (js.under.all ((Check.eq v (c.entry k j)).and (pair.and triple)))

private def certCheck : Check VerifierInput (fun a => Valid a.1 a.2) := by
  let s := Read.self (α := VerifierInput)
  exact (check_index s.first.second s.second.first).and
    ((check_index s.second.second.first s.second.second.second.first).and
      (check_edges.and (check_cover.and (check_labels.and check_levels))))

private theorem cert_decodable : PolyDecodable VerifierInput :=
  polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod polyDecodable_nat (polyDecodable_list
            (polyDecodable_list polyDecodable_nat))))))

private def verify (p : (List Bool) × (List Bool)) : Bool :=
  let input := delimit p.1 ++ p.2
  (bitDecode (α := VerifierInput) input).isSome && certCheck.run input

private theorem verify_poly : IsPolyTime verify := by
  let read : (List Bool) → (List Bool) := fun s =>
    delimit (unframeBits (firstFrame s)) ++ unframeBits (afterFrame s)
  have huf : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hp : IsPolyTime read :=
    polyPack (polyFirstFrame.comp huf) (polyAfterFrame.comp huf)
  apply polyFromRaw (combine Bool.and (cert_decodable _ hp) (hp.comp certCheck.poly))
  intro p
  obtain ⟨x, w⟩ := p
  change ((bitDecode (α := VerifierInput) (read (delimit (bitEncode x) ++ bitEncode w))).isSome &&
    certCheck.run (read (delimit (bitEncode x) ++ bitEncode w))) = verify (x, w)
  rw [show read (delimit (bitEncode x) ++ bitEncode w) = delimit x ++ w by
    simp [read, unframeBits_encode]]
  rfl

private theorem verify_spec (x w : (List Bool)) :
    verify (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Valid i c := by
  unfold verify
  cases h : bitDecode (α := VerifierInput) (delimit x ++ w) with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨i, c, hi, hc, _⟩
    rw [decode_pack hi hc] at h
    contradiction
  | some a =>
    have hz := decode_pair_fields h
    simp only [firstFrame_delimit, afterFrame_delimit] at hz
    simp only [h, Option.isSome_some, Bool.true_and, certCheck.spec h, hz.1,
      hz.2, Option.some.injEq]
    exact ⟨fun hv => ⟨_, _, rfl, rfl, hv⟩, by rintro ⟨_, _, rfl, rfl, hv⟩; exact hv⟩

private def certificateBound {R : Type} [Semiring R] (n : R) : R :=
  let k := 2 * n
  let b := bitBound (k ^ 2 + 1)
  2 * (n * (2 * n + 1)) + 2 * (k * (2 * (n + 1) + 1)) + 2 * (k * (2 * k + 1)) +
    2 * b + 4 + k * (2 * (k * (2 * b + 1)) + 1)

private theorem range_bits (m n : ℕ) (h : m ≤ n) :
    (bitEncode (List.range m)).length ≤ n * (2 * n + 1) := by
  exact Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ _
    (by simpa using h) (fun _ hj => (List.mem_range.mp hj).trans_le h)

private theorem framed_list_bound {α : Type} [BitstringEncoding α] (xs : List α) (n : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ n) :
    (bitEncode xs).length ≤ xs.length * (2 * n + 1) := by
  induction xs with
  | nil => rw [List.length_nil, Nat.zero_mul]; rfl
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self)
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ (xs.length + 1) * _
    rw [List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
    omega

private theorem certificate_short {x : (List Bool)} {i : LeafPowerRecognitionInstance}
    (hx : bitDecode x = some i) (hi : WellFormed i) (hf : LeafPowerRecognitionFeasible i) :
    ∃ c : Certificate, Valid i c ∧ (bitEncode c).length ≤ certificateBound x.length := by
  obtain ⟨c, hc, hI, hLabels, hJ, hRows, hrow, hθ⟩ := short_valid hi hf
  refine ⟨c, hc, ?_⟩
  let n := x.length
  let k := 2 * n
  let b := bitBound (k ^ 2 + 1)
  have he : i.2.length ≤ n := decoded_snd_list_length_le hx
  have hl : c.2.1.length ≤ k := by
    rw [hLabels]
    exact (endpointLabels_length _).trans (Nat.mul_le_mul_left _ he)
  have hB : bitBound (c.2.1.length ^ 2 + 1) ≤ b := by
    have hN := Nat.add_le_add_right (Nat.pow_le_pow_left hl 2) 1
    dsimp [bitBound, b]
    gcongr
  have hn : i.1.size ≤ n + 1 := by
    obtain ⟨p, r, hx', hp, _⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    have hh := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, nat_of_decode hp] at hh
    have hl := congrArg List.length hx'
    simp only [List.length_append, length_delimit] at hl
    dsimp [n]
    omega
  have hL : (bitEncode c.2.1).length ≤ k * (2 * (n + 1) + 1) := by
    refine (list_nat_encode_length_le _ (n + 1) (fun a ha => ?_)).trans
      (Nat.mul_le_mul_right _ hl)
    rw [hLabels] at ha
    obtain ⟨e, he, h | h⟩ := (endpoints_mem _ _).mp ha
    · subst a
      exact (Nat.size_le_size (hi.2 e he).1.le).trans hn
    · subst a
      exact (Nat.size_le_size (hi.2 e he).2.1.le).trans hn
  have hR : (bitEncode c.2.2.2.2).length ≤ k * (2 * (k * (2 * b + 1)) + 1) := by
    apply (framed_list_bound _ (k * (2 * b + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (hRows.le.trans hl))
    intro row hr
    have h := hrow row hr
    exact (list_nat_encode_length_le _ b (fun a ha => (h.2 a ha).trans hB)).trans
      (Nat.mul_le_mul_right _ (h.1.le.trans hl))
  have hIe : (bitEncode c.1).length ≤ n * (2 * n + 1) := hI ▸ range_bits _ _ he
  have hJe : (bitEncode c.2.2.1).length ≤ k * (2 * k + 1) := hJ ▸ range_bits _ _ hl
  change (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++
    (delimit (bitEncode c.2.2.1) ++ (delimit (bitEncode c.2.2.2.1) ++
    bitEncode c.2.2.2.2)))).length ≤ certificateBound n
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have ht := hθ.trans hB
  change _ ≤ 2 * (n * (2 * n + 1)) + 2 * (k * (2 * (n + 1) + 1)) +
    2 * (k * (2 * k + 1)) + 2 * b + 4 + k * (2 * (k * (2 * b + 1)) + 1)
  omega

/-- **LEAF POWER RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem leafPowerRecognition_mem_NP :
    leafPowerRecognitionDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨certificateBound Polynomial.X, verify, verify_poly, fun x => ?_⟩
  have hp : (certificateBound Polynomial.X).eval x.length = certificateBound x.length := by
    simp [certificateBound, bitBound]
  rw [hp]
  change leafPowerRecognitionDec x = true ↔ _
  constructor
  · intro h
    unfold leafPowerRecognitionDec at h
    split at h
    · rename_i i hi
      obtain ⟨hW, hF⟩ := of_decide_eq_true h
      obtain ⟨c, hV, hc⟩ := certificate_short hi hW hF
      exact ⟨bitEncode c, hc, (verify_spec _ _).mpr ⟨i, c, hi, bitDecode_bitEncode _, hV⟩⟩
    · contradiction
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, c, hi, _, hv⟩ := (verify_spec _ _).mp hw
    simp only [leafPowerRecognitionDec, hi, decide_eq_true_eq]
    exact valid_sound hv

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition
