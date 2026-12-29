/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwoDefs
public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.Copies
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.Extract
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.Layout
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Guarded joins

A graph `B` whose vertices are split into guarded and unguarded ones is admissible when its
edges split into two caterpillar forests in each of which every unguarded vertex has degree at
most two. The guarded join of `B` takes `k` disjoint copies of `B` and four new, pairwise
non-adjacent vertices, the guards, each adjacent to every guarded vertex of every copy.

For a finite graph `B` the guarded join is a weak rectangle visibility graph exactly when
`B` is admissible, provided `B` is bipartite between its guarded and unguarded vertices,
has no four-cycle, and `k ≥ 53`. The construction of a layout only requires the guarded
vertices to be independent and works for any number of copies.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
open Internal

/-- Two edge-disjoint caterpillar forests covering `B`, each of degree at most two off `guarded`. -/
def Admissible {V : Type*} (B : SimpleGraph V) (guarded : V → Prop) : Prop :=
  ∃ H₁ H₂ : SimpleGraph V, H₁ ⊔ H₂ = B ∧ Disjoint H₁ H₂ ∧
    IsCaterpillarForest H₁ ∧ IsCaterpillarForest H₂ ∧
    ∀ u, ¬ guarded u → ∀ s : Finset V,
      ((∀ w ∈ s, H₁.Adj u w) → s.card ≤ 2) ∧ ((∀ w ∈ s, H₂.Adj u w) → s.card ≤ 2)

/-- `k` disjoint copies of `B` and four independent guards joined to every guarded vertex. -/
def guardedJoin {V : Type*} (B : SimpleGraph V) (guarded : V → Prop) (k : ℕ) :
    SimpleGraph ((Fin k × V) ⊕ Fin 4) where
  Adj x y :=
    match x, y with
    | Sum.inl (i, v), Sum.inl (j, w) => i = j ∧ B.Adj v w
    | Sum.inl (_, v), Sum.inr _ => guarded v
    | Sum.inr _, Sum.inl (_, w) => guarded w
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro x y h
    rcases x with ⟨i, v⟩ | g <;> rcases y with ⟨j, w⟩ | g' <;> simp_all [B.adj_comm]⟩
  loopless := ⟨by
    intro x h
    rcases x with ⟨i, v⟩ | g <;> simp_all⟩

/-- The disjoint union of `k` copies of a graph. -/
private def copies {V : Type*} (k : ℕ) (H : SimpleGraph V) : SimpleGraph (Fin k × V) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- Spine ranks of a graph are spine ranks in every copy. -/
private theorem spineRanks_copies {V : Type*} {H : SimpleGraph V} {r : V → ℕ}
    (h : SpineRanks H r) (k : ℕ) : SpineRanks (copies k H) fun x => r x.2 where
  ne _ _ hxy := h.ne hxy.2
  up _ _ _ hxy hxz h₁ h₂ := Prod.ext (hxy.1.symm.trans hxz.1) (h.up hxy.2 hxz.2 h₁ h₂)
  down _ _ _ hxy hxz h₁ h₂ h₃ h₄ :=
    Prod.ext (hxy.1.symm.trans hxz.1) (h.down hxy.2 hxz.2 h₁ h₂ h₃ h₄)

/-- All guarded joins of a finite admissible graph with independent guarded vertices lay out. -/
theorem weak_of_admissible {V : Type*} [Finite V] (B : SimpleGraph V) (guarded : V → Prop)
    (hA : ∀ v w, guarded v → guarded w → ¬ B.Adj v w) (hB : Admissible B guarded) (k : ℕ) :
    IsWeakRectangleVisibilityGraph (guardedJoin B guarded k) := by
  obtain ⟨H₁, H₂, hsup, hdis, hc₁, hc₂, hdeg⟩ := hB
  have hH₁ : H₁ ≤ B := hsup ▸ le_sup_left
  have hH₂ : H₂ ≤ B := hsup ▸ le_sup_right
  obtain ⟨r₁, h₁, hr₁⟩ := exists_spineRanks_pos hc₁ (fun v w hv hw h => hA v w hv hw (hH₁ h))
    fun u hu s => (hdeg u hu s).1
  obtain ⟨r₂, h₂, hr₂⟩ := exists_spineRanks_pos hc₂ (fun v w hv hw h => hA v w hv hw (hH₂ h))
    fun u hu s => (hdeg u hu s).2
  obtain ⟨a₁, b₁, hm₁⟩ := exists_intervalModel (spineRanks_copies h₁ k)
    (P := fun x => guarded x.2) fun x hx => hr₁ x.2 hx
  obtain ⟨a₂, b₂, hm₂⟩ := exists_intervalModel (spineRanks_copies h₂ k)
    (P := fun x => guarded x.2) fun x hx => hr₂ x.2 hx
  refine weak_of_intervalModels hm₁ hm₂ (fun x y hx hy => ?_) (fun x y hxy => ?_)
    (fun x g hxg => hxg) fun g g' hgg => hgg
  · exact SimpleGraph.disjoint_left.mp hdis x.2 y.2 hx.2 hy.2
  · obtain ⟨hij, hadj⟩ := hxy
    rw [← hsup] at hadj
    exact hadj.imp (fun h => ⟨hij, h⟩) fun h => ⟨hij, h⟩

/-- The edges of `F` whose ends see each other horizontally in the layout `R`. -/
private def horizontal {W : Type*} (F : SimpleGraph W) (R : W → Rect) : SimpleGraph W where
  Adj u v := F.Adj u v ∧ ∃ C : Rect, C.NonDegenerate ∧
    (HBand (R u) (R v) C ∨ HBand (R v) (R u) C) ∧ ∀ w, Disjoint C.region (R w).interiorRegion
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h' => ⟨h'.1, h'.2.1.symm, h'.2.2⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A band in a layout is horizontal either in that layout or after swapping the axes. -/
private theorem horizontal_or_swap {W : Type*} {F : SimpleGraph W} {R : W → Rect}
    (hR : IsRectangleLayout R) (hF : ∀ u v, F.Adj u v → ∃ C, IsBandOfVisibility R u v C) {u v : W}
    (huv : F.Adj u v) :
    (horizontal F R).Adj u v ∨ (horizontal F fun w => (R w).swap).Adj u v := by
  obtain ⟨C, hC⟩ := hF u v huv
  have hsw : ∀ w, Disjoint C.swap.region (R w).swap.interiorRegion := fun w =>
    (disjoint_interior_swap hC.1 (hR.1 w)).mpr (hC.2.2 w)
  rcases band_cases hR hC with h | h | h | h
  · exact .inl ⟨huv, C, hC.1, .inl h, hC.2.2⟩
  · exact .inl ⟨huv, C, hC.1, .inr h, hC.2.2⟩
  · exact .inr ⟨huv, C.swap, nonDegenerate_swap.mpr hC.1, .inl h, hsw⟩
  · exact .inr ⟨huv, C.swap, nonDegenerate_swap.mpr hC.1, .inr h, hsw⟩

/-- No two rectangles see each other in both directions. -/
private theorem not_horizontal_swap {W : Type*} {F : SimpleGraph W} {R : W → Rect} {u v : W}
    (h₁ : (horizontal F R).Adj u v) (h₂ : (horizontal F fun w => (R w).swap).Adj u v) : False := by
  obtain ⟨-, C, hC, h, -⟩ := h₁
  obtain ⟨-, C', hC', h', -⟩ := h₂
  have hx : (R u).1 < (R v).2.1 ∧ (R v).1 < (R u).2.1 := by
    rcases h' with h' | h'
    · exact (h'.facts hC').2
    · exact (h'.facts hC').2.symm
  rcases h with h | h
  · exact (h.facts hC).1.not_gt hx.2
  · exact (h.facts hC).1.not_gt hx.1

/-- Two sets covering the four guards and each missing at least two contain two each. -/
private theorem exactly_two {P Q : Fin 4 → Prop} (h : ∀ g, P g ∨ Q g)
    (hP : ∀ g, ∃ g', g' ≠ g ∧ ¬ P g') (hQ : ∀ g, ∃ g', g' ≠ g ∧ ¬ Q g') :
    ∃ p q, p < q ∧ ∀ g, P g ↔ g = p ∨ g = q := by
  classical
  have le {P : Fin 4 → Prop} (hP : ∀ g, ∃ g', g' ≠ g ∧ ¬ P g') :
      (Finset.univ.filter P).card ≤ 2 := by
    by_contra hlt
    have h₁ : ((Finset.univ.filter P)ᶜ).card ≤ 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨g, hg⟩ := Finset.card_le_one_iff_subset_singleton.mp h₁
    obtain ⟨g', hne, hg'⟩ := hP g
    exact hne (Finset.mem_singleton.mp (hg (Finset.mem_compl.mpr fun h =>
      hg' (Finset.mem_filter.mp h).2)))
  have h₁ : (Finset.univ : Finset (Fin 4)) ⊆ Finset.univ.filter P ∪ Finset.univ.filter Q :=
    fun g _ => Finset.mem_union.mpr ((h g).imp
      (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ g, h⟩)
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ g, h⟩)
  have h₂ := (Finset.card_le_card h₁).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h₂
  have h₃ := le hP
  have h₄ := le hQ
  obtain ⟨p, q, hpq, h₅⟩ := Finset.card_eq_two.mp (by omega : (Finset.univ.filter P).card = 2)
  have h₆ (g : Fin 4) : P g ↔ g = p ∨ g = q := by
    simpa using congrArg (g ∈ ·) h₅
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact ⟨p, q, hlt, h₆⟩
  · exact ⟨q, p, hlt, fun g => (h₆ g).trans or_comm⟩

/-- Let `B` be finite and bipartite between guarded and unguarded vertices, with no four-cycle.
A weak rectangle visibility layout of its guarded join with `k ≥ 53` copies implies that `B` is
admissible. -/
theorem admissible_of_weak {V : Type*} [Finite V] (B : SimpleGraph V) (guarded : V → Prop)
    (hA : ∀ v w, guarded v → guarded w → ¬ B.Adj v w)
    (hU : ∀ v w, ¬ guarded v → ¬ guarded w → ¬ B.Adj v w)
    (hC4 : ∀ u u' a b, u ≠ u' → a ≠ b → B.Adj u a → B.Adj u b → B.Adj u' a → B.Adj u' b → False)
    (k : ℕ) (hk : 53 ≤ k) (h : IsWeakRectangleVisibilityGraph (guardedJoin B guarded k)) :
    Admissible B guarded := by
  classical
  obtain ⟨R, hR, hb⟩ := h
  have cover {u v} (huv : (guardedJoin B guarded k).Adj u v) := horizontal_or_swap hR hb huv
  obtain ⟨D₁⟩ := exists_barDrawing hR (G := horizontal (guardedJoin B guarded k) R)
    fun u v h => h.2
  obtain ⟨D₂⟩ := exists_barDrawing (isRectangleLayout_swap hR)
    (G := horizontal (guardedJoin B guarded k) fun w => (R w).swap) fun u v h => h.2
  -- Some copy is regular in both directions.
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c : Fin k, ¬ Irregular D₁ c ∧ ¬ Irregular D₂ c := by
    by_contra hno
    have h₁ : (Finset.univ : Finset (Fin k)) ⊆ (Finset.univ.filter fun c => Irregular D₁ c) ∪
        Finset.univ.filter fun c => Irregular D₂ c := fun c _ => by
      by_contra hc
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hc
      exact hno ⟨c, hc⟩
    have h₂ := (Finset.card_le_card h₁).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at h₂
    have h₃ := card_irregular_le D₁
    have h₄ := card_irregular_le D₂
    omega
  have hbip (v w : V) (h : B.Adj v w) : guarded v ↔ ¬ guarded w :=
    ⟨fun hv hw => hA v w hv hw h, fun hw => not_not.mp fun hv => hU v w hv hw h⟩
  obtain ⟨hf₁, hd₁⟩ := caterpillar_of_regular D₁ hc₁ (fun c v g h => h.1)
    (fun v hv => exactly_two (fun g => cover (u := .inl (c, v)) (v := .inr g) hv)
      (misses_guard_of_regular hc₁ v) (misses_guard_of_regular hc₂ v))
    (fun v w h => hbip v w h.1.2) fun u u' a b hu ha h₁ h₂ h₃ h₄ =>
      hC4 u u' a b hu ha h₁.1.2 h₂.1.2 h₃.1.2 h₄.1.2
  obtain ⟨hf₂, hd₂⟩ := caterpillar_of_regular D₂ hc₂ (fun c v g h => h.1)
    (fun v hv => exactly_two (fun g => (cover (u := .inl (c, v)) (v := .inr g) hv).symm)
      (misses_guard_of_regular hc₂ v) (misses_guard_of_regular hc₁ v))
    (fun v w h => hbip v w h.1.2) fun u u' a b hu ha h₁ h₂ h₃ h₄ =>
      hC4 u u' a b hu ha h₁.1.2 h₂.1.2 h₃.1.2 h₄.1.2
  refine ⟨_, _, ?_, ?_, hf₁, hf₂, fun u hu s => ⟨hd₁ u hu s, hd₂ u hu s⟩⟩
  · ext v w
    exact ⟨fun h => h.elim (fun h => h.1.2) fun h => h.1.2,
      fun h => cover (u := .inl (c, v)) (v := .inl (c, w)) ⟨rfl, h⟩⟩
  · exact SimpleGraph.disjoint_left.mpr fun v w h₁ h₂ => not_horizontal_swap h₁ h₂

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
