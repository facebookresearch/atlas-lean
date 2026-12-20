/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : StarThreeColorabilityPlanarBipartiteInstance) :
    starThreeColorabilityPlanarBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧
        StarThreeColorabilityPlanarBipartiteFeasible i := by
  simp [starThreeColorabilityPlanarBipartiteDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : StarThreeColorabilityPlanarBipartiteInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A closed segment does not depend on the order of its endpoints. -/
private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  ext p
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- An edge-list graph is planar when an injective drawing `f` of its vertices makes the segments
of any two entries of the list meet only in common endpoints. -/
private theorem edgeGraph_isPlanar {n : ℕ} (es : List (ℕ × ℕ)) (f : ℕ → ℝ × ℝ)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hes : es.Pairwise fun e e' =>
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2}) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  have key : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2} := by
    let : Std.Symm fun e e' : ℕ × ℕ =>
        Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
          {f e.1, f e.2} ∩ {f e'.1, f e'.2} :=
      ⟨fun e e' h => by rwa [Set.inter_comm, Set.inter_comm {f e'.1, f e'.2}]⟩
    exact hes.forall
  right
  refine ⟨fun v => f v, fun a b h => Fin.ext (hinj _ a.2 _ b.2 h),
    fun v w h e => h.ne (Fin.ext (hinj _ v.2 _ w.2 e)), ?_⟩
  intro v w x y h₁ h₂ hne
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  have hne' : ∀ {a b c d : Fin n}, ({a, b} : Set (Fin n)) ≠ {c, d} →
      ((a : ℕ), (b : ℕ)) ≠ ((c : ℕ), (d : ℕ)) := fun h e => by
    simp only [Prod.mk.injEq] at e
    exact h (by rw [Fin.ext e.1, Fin.ext e.2])
  have h₂' : ({v, w} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm y]
  have h₃' : ({w, v} : Set (Fin n)) ≠ {x, y} := by rwa [Set.pair_comm w]
  have h₄' : ({w, v} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm w, Set.pair_comm y]
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
  · exact key _ h₁ _ h₂ (hne' hne)
  · simpa only [segment_comm (f y), Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₂')
  · simpa only [segment_comm (f w), Set.pair_comm (f w)] using key _ h₁ _ h₂ (hne' h₃')
  · simpa only [segment_comm (f w), Set.pair_comm (f w), segment_comm (f y),
      Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₄')

/-- The path on four vertices drawn on a line. -/
private theorem p4_isPlanar : (Graph ((4, [(0, 1), (1, 2), (2,
    3)]) : StarThreeColorabilityPlanarBipartiteInstance)).IsPlanar := by
  have key : ∀ a < 4, ∀ b < 4, ([2, 3, 4, 5] : List ℕ).getD a 0 = ([2, 3, 4, 5] : List ℕ).getD b 0 →
      a = b := by decide
  refine edgeGraph_isPlanar _ (fun k => ((([2, 3, 4, 5] : List ℕ).getD k 0 : ℝ),
    (([2, 2, 2, 2] : List ℕ).getD k 0 : ℝ))) (fun a ha b hb h => key a ha b hb (by
      have := congrArg Prod.fst h
      simp only at this
      exact_mod_cast this)) ?_
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (3, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (4, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]

/-- The triangle drawn on three points. -/
private theorem triangle_isPlanar : (Graph ((3, [(0, 1), (1, 2), (0,
    2)]) : StarThreeColorabilityPlanarBipartiteInstance)).IsPlanar := by
  have key : ∀ a < 3, ∀ b < 3, ([2, 4, 3] : List ℕ).getD a 0 = ([2, 4, 3] : List ℕ).getD b 0 →
      a = b := by decide
  refine edgeGraph_isPlanar _ (fun k => ((([2, 4, 3] : List ℕ).getD k 0 : ℝ),
    (([2, 2, 4] : List ℕ).getD k 0 : ℝ))) (fun a ha b hb h => key a ha b hb (by
      have := congrArg Prod.fst h
      simp only at this
      exact_mod_cast this)) ?_
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (4, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (2, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (3, 4) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]

/-- The path `0 - 1 - 2 - 3`. -/
private abbrev p4 : StarThreeColorabilityPlanarBipartiteInstance := (4, [(0, 1), (1, 2), (2, 3)])

/-- Colors `0, 1, 0, 1` on the path. -/
private def alt : Fin 4 → Fin 3 := ![0, 1, 0, 1]

/-- Colors `0, 1, 0, 2` on the path. -/
private def star : Fin 4 → Fin 3 := ![0, 1, 0, 2]

/-- A coloring of the path from its color function. -/
private def pathColoring (f : Fin 4 → Fin 3) (hf : ∀ u v : Fin 4, u ≠ v ∧ (((u : ℕ),
    (v : ℕ)) ∈ p4.2 ∨
    ((v : ℕ), (u : ℕ)) ∈ p4.2) → f u ≠ f v) : (Graph p4).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk f fun {u v} h => hf u v ((graph_adj _ _ _).1 h)

/-- The proper coloring `0, 1, 0, 1` two-colors the whole path, so it is not a star coloring. -/
example : ¬ IsStarColoring (pathColoring alt (by decide)) := by
  intro h
  exact h (w := 0) (x := 1) (y := 2) (z := 3) ((graph_adj _ _ _).2 (by decide))
    ((graph_adj _ _ _).2 (by decide)) ((graph_adj _ _ _).2 (by decide)) (by decide) (by decide)
    (by decide) ⟨rfl, rfl⟩

set_option synthInstance.maxSize 512 in
/-- The path on four vertices is planar and bipartite, and `0, 1, 0, 2` is a star coloring: the
decision problem accepts. -/
example : starThreeColorabilityPlanarBipartiteDec (bitEncode p4) = true := by
  let : DecidableRel (Graph p4).Adj := fun u v => decidable_of_iff _ (graph_adj p4 u v).symm
  have hw : WellFormed p4 := by
    refine ⟨by decide, ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2,
        Nat.mod_lt _ two_pos⟩ : Fin 2))
      fun {u v} h => ?_⟩, p4_isPlanar⟩
    rw [graph_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all
  have key : ∀ w x y z : Fin p4.1, (Graph p4).Adj w x → (Graph p4).Adj x y → (Graph p4).Adj y z →
      w ≠ y → w ≠ z → x ≠ z → ¬ (star w = star y ∧ star x = star z) := by decide
  have hf : StarThreeColorabilityPlanarBipartiteFeasible p4 :=
    ⟨pathColoring star (by decide), fun w x y z h₁ h₂ h₃ h₄ h₅ h₆ =>
      key w x y z h₁ h₂ h₃ h₄ h₅ h₆⟩
  simp [starThreeColorabilityPlanarBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- The triangle is planar and star 3-colorable (a path on four distinct vertices needs four
vertices), but it is not bipartite: the decision problem rejects it. -/
example : StarThreeColorabilityPlanarBipartiteFeasible ((3, [(0, 1), (1, 2), (0,
    2)]) : StarThreeColorabilityPlanarBipartiteInstance) ∧
    starThreeColorabilityPlanarBipartiteDec (bitEncode ((3, [(0, 1), (1, 2), (0,
        2)]) : StarThreeColorabilityPlanarBipartiteInstance)) = false := by
  let : DecidableRel (Graph ((3, [(0, 1), (1, 2), (0,
      2)]) : StarThreeColorabilityPlanarBipartiteInstance)).Adj :=
          fun u v => decidable_of_iff _ (graph_adj ((3, [(0, 1), (1, 2), (0,
              2)]) : StarThreeColorabilityPlanarBipartiteInstance) u v).symm
  have hadj : ∀ a b : Fin 3, a ≠ b → ((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] ∨
      ((b : ℕ), (a : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] := by decide
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0,
      2)]) : StarThreeColorabilityPlanarBipartiteInstance) := by
    rintro ⟨-, ⟨c⟩, -⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact c.valid ((graph_adj _ _ _).2 ⟨hab, hadj a b hab⟩) he
  refine ⟨⟨SimpleGraph.Coloring.mk id fun h => h.ne, fun w x y z _ _ _ h₁ h₂ h₃ => ?_⟩,
    by simp [starThreeColorabilityPlanarBipartiteDec, bitDecode_bitEncode, hw]⟩
  intro ⟨e₁, e₂⟩
  exact h₁ e₁

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)]) : StarThreeColorabilityPlanarBipartiteInstance) :=
    fun h => absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : starThreeColorabilityPlanarBipartiteDec [true] = false := by
  have h : bitDecode (α := StarThreeColorabilityPlanarBipartiteInstance) [true] = none := rfl
  simp [starThreeColorabilityPlanarBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite
