/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ChartOrder

/-!
# Charts on lists of edges

Only four coordinate values per listed edge enter the ranking.
Pullback of a chart allows both orientations of a listed pair.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

variable {A B X : Type*} [LinearOrder X] {p : B → X × X}

private theorem flip {a b c d : B} (h : Compatible p a b c d) : Compatible p b a c d := by
  intro hn z hz
  rw [Sym2.eq_swap] at hn
  rw [Set.uIcc_comm] at hz
  obtain ⟨v,h₁,h₂⟩ := h hn z hz
  exact ⟨v, h₁.symm, h₂⟩

private theorem exchange {a b c d : B} (h : Compatible p a b c d) :
    Compatible p c d a b := by
  intro hn z hz
  obtain ⟨v,h₁,h₂,h₃⟩ := h hn.symm z ⟨hz.2, hz.1⟩
  exact ⟨v, h₂, h₁, h₃⟩

/-- Pull a chart back along a map preserving edges up to reversal
and injective on the endpoints used by the source relation. -/
theorem Chart.pull {E : A → A → Prop} {F : B → B → Prop} (h : Chart F p)
    {g : A → B} (hg : ∀ ⦃a b⦄, E a b → F (g a) (g b) ∨ F (g b) (g a))
    (hi : ∀ ⦃a b c d⦄, E a b → E c d → ∀ v w, (v = a ∨ v = b) →
      (w = c ∨ w = d) → g v = g w → v = w) : Chart E (p ∘ g) := by
  constructor
  · intro a b he
    rcases hg he with t | t
    · exact h.axis t
    · exact ⟨(h.axis t).1.symm, (h.axis t).2.imp Eq.symm Eq.symm⟩
  intro a b c d he hf
  have hm : Compatible p (g a) (g b) (g c) (g d) := by
    rcases hg he with u | u <;> rcases hg hf with v | v
    · exact h.meet u v
    · exact exchange (flip (h.meet v u))
    · exact flip (h.meet u v)
    · exact flip (exchange (flip (h.meet v u)))
  have hac := hi he hf a c (.inl rfl) (.inl rfl)
  have had := hi he hf a d (.inl rfl) (.inr rfl)
  have hbc := hi he hf b c (.inr rfl) (.inl rfl)
  have hbd := hi he hf b d (.inr rfl) (.inr rfl)
  simp only [compatible_iff, Function.comp_apply, ne_eq, Sym2.eq_iff] at hm ⊢
  grind

/-- Ordered pairs listed as edges, without symmetrization. -/
def Listed (es : List (A × A)) (a b : A) := (a,b) ∈ es

/-- A chart of a list of edges can be ranked with both coordinates
of each endpoint strictly below four times the list length. -/
theorem Chart.rank {es : List (B × B)} (h : Chart (Listed es) p) :
    ∃ q : B → ℕ × ℕ, Chart (Listed es) q ∧ ∀ ⦃a b⦄, Listed es a b →
      (q a).1 < 4 * es.length ∧ (q a).2 < 4 * es.length ∧
      (q b).1 < 4 * es.length ∧ (q b).2 < 4 * es.length := by
  let row := fun e : B × B => [(p e.1).1, (p e.1).2, (p e.2).1, (p e.2).2]
  let s := (es.flatMap row).toFinset
  have mem (a b : B) (he : Listed es a b) :
      ((p a).1 ∈ s ∧ (p a).2 ∈ s) ∧ ((p b).1 ∈ s ∧ (p b).2 ∈ s) := by
    have aux (x) (hx : x ∈ row (a,b)) : x ∈ s :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨(a,b), he, hx⟩)
    refine ⟨⟨aux _ ?_, aux _ ?_⟩, aux _ ?_, aux _ ?_⟩ <;> simp [row]
  have hc : s.card ≤ 4 * es.length := by
    apply (List.toFinset_card_le _).trans
    clear h mem s
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : (row e).length = 4 := rfl
      omega
  refine ⟨_, h.map (position_strict s) mem, ?_⟩
  intro a b he
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem a b he
  exact ⟨(position_lt h₁).trans_le hc, (position_lt h₂).trans_le hc,
    (position_lt h₃).trans_le hc, (position_lt h₄).trans_le hc⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
