/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Square

/-!
# Weights for the defining square

Give weight 39 to the distinguished first-type letter and 26 to the
other first-type letters. For the prescribed choices, two twisted
first-type turns with product one have weight 78 or determine reverse
readings with matching twists, provided the first twist map is injective
with malnormal image in its factor and the turns lie in that factor.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

variable {G H B : Type} [Group G] [Group H] [Group B]

/-- The relative girth bound passes through an embedding if all the new
letters are images of allowed old letters. -/
theorem Short.map {k : H →* B} {U : B → Prop} {V : G → Prop}
    (h : Short k U) {f : B →* G} (inj : Function.Injective f)
    (cover : ∀ x, V x → ∃ b, U b ∧ f b = x) : Short (f.comp k) V := by
  intro D r a b l ne len ok eq
  have lifts (d : D) : ∃ x, d ∈ l → U x ∧ f x = r d := by
    by_cases hd : d ∈ l
    · obtain ⟨x, hx⟩ := cover _ (ok d hd)
      exact ⟨x, fun _ => hx⟩
    exact ⟨1, fun h' => (hd h').elim⟩
  choose s hs using lifts
  have prod : (l.map fun d => (k (a d))⁻¹ * s d * k (b d)).prod = 1 := by
    apply inj
    rw [map_one, map_list_prod, List.map_map, ← eq]
    congr 1
    apply List.map_congr_left
    intro d hd
    simp only [Function.comp_apply, map_mul, map_inv, (hs d hd).2, MonoidHom.comp_apply]
  obtain ⟨x, y, p, q, e, inv, twists⟩ := h D s a b l ne len (fun d hd => (hs d hd).1) prod
  refine ⟨x, y, p, q, e, ?_, twists⟩
  rw [← (hs x (by simp [e])).2, ← (hs y (by simp [e])).2, inv, map_inv]

variable {t u w v : G} {U : Bool → Subgroup G} {j : Bool → H →* G}

/-- Typed square readings satisfy the local angle rules for some
weights if both twist maps are injective, the first image is relatively
malnormal, the side and signed-letter conditions hold, and the
second-type letters satisfy the relative girth bound. -/
theorem square_rules (ty : Typed U j (Reading t u w v))
    (inj : ∀ i, Function.Injective (j i)) (mal : MalnormalIn (U false) (j false).range)
    (s : Sides (j false).range t w) (c : Choices w u v)
    (short : Short (j true) (fun x => ∃ y z r, Reading t u w v true x y z r)) :
    ∃ A, Rules j (Reading t u w v) A := by
  classical
  let A (x : G) := if x = t then 39 else 26
  have out {x y z r} (a : Reading t u w v false x y z r) : x ∉ (j false).range := by
    rcases a.first with e | e | e <;> rw [e]
    · exact s.left
    · exact s.right
    · exact fun h => s.right ((j false).range.inv_mem_iff.mp h)
  refine ⟨A, inj, reading_rotates, ?_, ?_, ?_, fun _ _ _ _ => Reading.opposite s,
    ?_, fun _ _ _ _ _ _ _ _ => c.inverse s.inv, short⟩
  · intro x y z r _
    unfold A
    split <;> decide
  · have ne : w ≠ t := fun e => s.apart (by rw [e])
    have ni : w⁻¹ ≠ t := fun e => ne (by rw [← inv_inv w, e, s.inv])
    intro x y z r a
    cases a <;> simp [A, ne, ni]
  · intro x y z r a b d eq
    apply out a
    rw [twist, mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul] at eq
    exact ⟨b * d⁻¹, by rw [map_mul, map_inv, ← eq]⟩
  intro x y z r x' y' z' r' a b p q l m prod
  have hx : x⁻¹ = t ∨ x⁻¹ = w ∨ x⁻¹ = w⁻¹ := by
    rcases a.first with e | e | e <;> simp [e, s.inv]
  have e := s.unique hx b.first (twisted_pair prod)
  subst x'
  by_cases he : x = t
  · left
    simp [he, s.inv, A]
  have hn : x⁻¹ ≠ t := fun k => he (by rw [← inv_inv x, k, s.inv])
  exact .inr ⟨matching (inj false) mal (ty.first a) (out a) prod,
    c.first_inverse s.inv a b he hn rfl⟩

end MathlibExt.GroupTheory.PeriodicStabilizer
