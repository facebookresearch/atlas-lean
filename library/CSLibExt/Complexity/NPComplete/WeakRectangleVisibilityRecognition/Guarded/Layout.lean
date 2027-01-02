/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.Intervals
public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.IntLayout
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

/-!
# Layouts from two interval models

Let two graphs on the same finite vertex set have no common edge, and let each have an
interval model. The products of the intervals, those of the second model along the `x` axis
and those of the first along the `y` axis, are disjoint rectangles. Two vertices adjacent
in the first graph see each other horizontally, and those adjacent in the second graph see
each other vertically. Four bars around all these rectangles see every vertex with a private
segment in both models. In particular, `weak_of_intervalModels` gives a layout for any graph
on these vertices and four independent guards whose original edges belong to one of the two
graphs and whose guard edges go only to vertices with private segments in both models.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal

variable {W : Type*}

/-- A valid integer layout with an unobstructed band for each edge gives a weak layout. -/
private theorem weak_of_intRects {G : SimpleGraph W} (R : W → IRect) (hv : ∀ v, (R v).Valid)
    (hd : ∀ u v, u ≠ v → (R u).Apart (R v))
    (hb : ∀ u v, G.Adj u v → ∃ B : IRect, B.Valid ∧ ((R u).HB (R v) B ∨ (R v).HB (R u) B ∨
      (R u).VB (R v) B ∨ (R v).VB (R u) B) ∧ ∀ w, B.Avoids (R w)) :
    IsWeakRectangleVisibilityGraph G := by
  refine ⟨fun v => (R v).toRect, ⟨fun v => IRect.valid_toRect (hv v), fun u v huv =>
    IRect.apart_toRect (hv u) (hv v) (hd u v huv)⟩, fun u v huv => ?_⟩
  obtain ⟨B, hB, hc, ha⟩ := hb u v huv
  have hB' := IRect.valid_toRect hB
  have hav (w : W) : Disjoint B.toRect.region ((fun v => (R v).toRect) w).interiorRegion :=
    IRect.avoids_toRect hB (hv w) (ha w)
  refine ⟨B.toRect, ?_⟩
  rcases hc with h | h | h | h
  · exact isBand_of_hband (R := fun v => (R v).toRect) hB' (IRect.hb_toRect h) hav
  · exact (isBand_of_hband (R := fun v => (R v).toRect) hB' (IRect.hb_toRect h) hav).symm
  · exact isBand_of_vband (R := fun v => (R v).toRect) hB' (IRect.vb_toRect h) hav
  · exact (isBand_of_vband (R := fun v => (R v).toRect) hB' (IRect.vb_toRect h) hav).symm

/-- Products of intervals surrounded by a bar on each of the four sides. -/
private def frameRect (a₁ b₁ a₂ b₂ : W → ℕ) (L : ℕ) : W ⊕ Fin 4 → IRect
  | .inl v => (a₂ v, b₂ v, a₁ v, b₁ v)
  | .inr 0 => (-2, -1, 0, L)
  | .inr 1 => (L + 1, L + 2, 0, L)
  | .inr 2 => (0, L, -2, -1)
  | .inr 3 => (0, L, L + 1, L + 2)

/-- Two edge-disjoint interval models on a finite set give a weak layout with four guards on `P`. -/
theorem weak_of_intervalModels [Finite W] {H₁ H₂ : SimpleGraph W} {P : W → Prop}
    {a₁ b₁ a₂ b₂ : W → ℕ} (h₁ : IntervalModel H₁ P a₁ b₁) (h₂ : IntervalModel H₂ P a₂ b₂)
    (hdis : ∀ u v, H₁.Adj u v → ¬ H₂.Adj u v) {G : SimpleGraph (W ⊕ Fin 4)}
    (hG : ∀ u v, G.Adj (.inl u) (.inl v) → H₁.Adj u v ∨ H₂.Adj u v)
    (hG₁ : ∀ v g, G.Adj (.inl v) (.inr g) → P v) (hG₂ : ∀ g g', ¬ G.Adj (.inr g) (.inr g')) :
    IsWeakRectangleVisibilityGraph G := by
  obtain ⟨L, hL, hL₁, hL₂⟩ : ∃ L : ℕ, 0 < L ∧ (∀ v, b₁ v < L) ∧ ∀ v, b₂ v < L := by
    have := Fintype.ofFinite W
    refine ⟨Finset.univ.sup b₁ + Finset.univ.sup b₂ + 1, by omega, fun v => ?_, fun v => ?_⟩
    · have := Finset.le_sup (f := b₁) (Finset.mem_univ v)
      omega
    · have := Finset.le_sup (f := b₂) (Finset.mem_univ v)
      omega
  have k₁ := h₁.lt
  have k₂ := h₂.lt
  let R := frameRect a₁ b₁ a₂ b₂ L
  -- A band inside the bars avoids all rectangles if it avoids those of its ends and of the others.
  have avoids (B : IRect) (u v : W) (hx : -1 ≤ B.1 ∧ B.2.1 ≤ L + 1)
      (hy : -1 ≤ B.2.2.1 ∧ B.2.2.2 ≤ L + 1) (hu : B.Avoids (R (.inl u)))
      (hv : B.Avoids (R (.inl v))) (hw : ∀ w, w ≠ u → w ≠ v → B.Avoids (R (.inl w))) :
      ∀ w, B.Avoids (R w) := by
    rintro (w | g)
    · by_cases hwu : w = u
      · exact hwu ▸ hu
      by_cases hwv : w = v
      · exact hwv ▸ hv
      exact hw w hwu hwv
    · fin_cases g
      · exact .inr (.inl hx.1)
      · exact .inl hx.2
      · exact .inr (.inr (.inr hy.1))
      · exact .inr (.inr (.inl hy.2))
  -- The four bars see every vertex with `P`.
  have bars (v : W) (g : Fin 4) (hv : P v) : ∃ B : IRect, B.Valid ∧
      ((R (.inl v)).HB (R (.inr g)) B ∨ (R (.inr g)).HB (R (.inl v)) B ∨
        (R (.inl v)).VB (R (.inr g)) B ∨ (R (.inr g)).VB (R (.inl v)) B) ∧
      ∀ w, B.Avoids (R w) := by
    obtain ⟨s₁, t₁, hst₁, hs₁, ht₁, hw₁⟩ := h₁.own hv
    obtain ⟨s₂, t₂, hst₂, hs₂, ht₂, hw₂⟩ := h₂.own hv
    have := hL₁ v
    have := hL₂ v
    have := k₁ v
    have := k₂ v
    fin_cases g
    · refine ⟨(-1, a₂ v, s₁, t₁), ⟨?_, ?_⟩, .inr (.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩),
        avoids _ v v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hw _ => ?_⟩ <;>
        dsimp only [R, IRect.Avoids, frameRect] <;> first | omega | (have := hw₁ w hw; omega)
    · refine ⟨(b₂ v, L + 1, s₁, t₁), ⟨?_, ?_⟩, .inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
        avoids _ v v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hw _ => ?_⟩ <;>
        dsimp only [R, IRect.Avoids, frameRect] <;> first | omega | (have := hw₁ w hw; omega)
    · refine ⟨(s₂, t₂, -1, a₁ v), ⟨?_, ?_⟩, .inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)),
        avoids _ v v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hw _ => ?_⟩ <;>
        dsimp only [R, IRect.Avoids, frameRect] <;> first | omega | (have := hw₂ w hw; omega)
    · refine ⟨(s₂, t₂, b₁ v, L + 1), ⟨?_, ?_⟩, .inr (.inr (.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)),
        avoids _ v v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hw _ => ?_⟩ <;>
        dsimp only [R, IRect.Avoids, frameRect] <;> first | omega | (have := hw₂ w hw; omega)
  refine weak_of_intRects R ?_ ?_ ?_
  · rintro (v | g)
    · have := k₁ v
      have := k₂ v
      constructor <;> dsimp only [R, frameRect] <;> omega
    · fin_cases g <;> constructor <;> dsimp only [R, frameRect] <;> omega
  · -- The rectangles are pairwise apart.
    have out (v : W) (g : Fin 4) : (R (.inl v)).Apart (R (.inr g)) := by
      have := hL₁ v
      have := hL₂ v
      fin_cases g <;> dsimp only [R, IRect.Apart, frameRect] <;> omega
    rintro (u | g) (v | g') huv
    · have huv' : u ≠ v := fun e => huv (congrArg Sum.inl e)
      by_cases hadj : H₁.Adj u v
      · have := h₂.apart huv' (hdis u v hadj)
        dsimp only [R, IRect.Apart, frameRect]
        omega
      · have := h₁.apart huv' hadj
        dsimp only [R, IRect.Apart, frameRect]
        omega
    · exact out u g'
    · have := out v g
      dsimp only [IRect.Apart] at this ⊢
      tauto
    · have hgg : g ≠ g' := fun e => huv (congrArg Sum.inr e)
      fin_cases g <;> fin_cases g' <;> first
        | exact (hgg rfl).elim
        | (dsimp only [R, IRect.Apart, frameRect]; omega)
  · rintro (u | g) (v | g') hadj
    · have := hL₁ u
      have := hL₁ v
      have := hL₂ u
      have := hL₂ v
      have := k₁ u
      have := k₁ v
      have := k₂ u
      have := k₂ v
      rcases hG u v hadj with h | h
      · obtain ⟨s, t, hst, hu₁, hu₂, hv₁, hv₂, hw⟩ := h₁.shared h
        rcases h₂.apart h.ne (hdis u v h) with hlt | hlt
        · refine ⟨(b₂ u, a₂ v, s, t), ⟨?_, ?_⟩, .inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
            avoids _ u v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hwu hwv => ?_⟩ <;>
            dsimp only [R, IRect.Avoids, frameRect] <;>
            first | omega | (have := hw w hwu hwv; omega)
        · refine ⟨(b₂ v, a₂ u, s, t), ⟨?_, ?_⟩, .inr (.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩),
            avoids _ u v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hwu hwv => ?_⟩ <;>
            dsimp only [R, IRect.Avoids, frameRect] <;>
            first | omega | (have := hw w hwu hwv; omega)
      · obtain ⟨s, t, hst, hu₁, hu₂, hv₁, hv₂, hw⟩ := h₂.shared h
        rcases h₁.apart h.ne (fun h' => hdis u v h' h) with hlt | hlt
        · refine ⟨(s, t, b₁ u, a₁ v), ⟨?_, ?_⟩, .inr (.inr (.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)),
            avoids _ u v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hwu hwv => ?_⟩ <;>
            dsimp only [R, IRect.Avoids, frameRect] <;>
            first | omega | (have := hw w hwu hwv; omega)
        · refine ⟨(s, t, b₁ v, a₁ u), ⟨?_, ?_⟩, .inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)),
            avoids _ u v ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ fun w hwu hwv => ?_⟩ <;>
            dsimp only [R, IRect.Avoids, frameRect] <;>
            first | omega | (have := hw w hwu hwv; omega)
    · exact bars u g' (hG₁ u g' hadj)
    · obtain ⟨B, hB, hc, ha⟩ := bars v g (hG₁ v g hadj.symm)
      exact ⟨B, hB, by tauto, ha⟩
    · exact (hG₂ g g' hadj).elim

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal
