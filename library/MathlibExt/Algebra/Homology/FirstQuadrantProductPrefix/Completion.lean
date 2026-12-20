/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Stabilization
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The original product total is the limit of its actual prefixes

Every cochain degree stabilizes at its own finite diagonal. The compatible
cone from the original total is therefore limiting degreewise. Native
pointwise limit construction then gives a limit in cochain complexes.
This proves the completion comparison without a countable exactness or
category-wide completeness assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem stableInverseCone_fac (D : ℕᵒᵖ ⥤ C) (t s : Cone D) (N : ℕ)
    (stable : ∀ p : ℕ, N ≤ p → IsIso (t.π.app (op p)))
    (p : ℕ) (hp : N ≤ p) :
    letI := stable N (le_refl N)
    (s.π.app (op N) ≫ inv (t.π.app (op N))) ≫ t.π.app (op p) = s.π.app (op p) := by
  letI := stable N (le_refl N)
  letI := stable p hp
  let δ := D.map (homOfLE hp).op
  have ht : t.π.app (op p) ≫ δ = t.π.app (op N) := by
    simpa only [Functor.const_map, Category.id_comp] using
      (t.π.naturality (homOfLE hp).op).symm
  have hs : s.π.app (op p) ≫ δ = s.π.app (op N) := by
    simpa only [Functor.const_map, Category.id_comp] using
      (s.π.naturality (homOfLE hp).op).symm
  have hδ : δ = inv (t.π.app (op p)) ≫ t.π.app (op N) := by
    apply (cancel_epi (t.π.app (op p))).1
    rw [IsIso.hom_inv_id_assoc]
    exact ht
  letI : IsIso δ := by rw [hδ]; infer_instance
  apply (cancel_mono δ).1
  rw [Category.assoc, ht, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact hs.symm

private def stableInverseConeIsLimit (D : ℕᵒᵖ ⥤ C) (t : Cone D) (N : ℕ)
    (stable : ∀ p : ℕ, N ≤ p → IsIso (t.π.app (op p))) : IsLimit t := by
  letI := stable N (le_refl N)
  refine
    { lift := fun s => s.π.app (op N) ≫ inv (t.π.app (op N))
      fac := ?_
      uniq := ?_ }
  · intro s j
    let q := max N j.unop
    have hN : N ≤ q := le_max_left _ _
    have hj : j.unop ≤ q := le_max_right _ _
    let δ := D.map (homOfLE hj).op
    have ht : t.π.app (op q) ≫ δ = t.π.app j := by
      simpa only [Functor.const_map, Category.id_comp] using
        (t.π.naturality (homOfLE hj).op).symm
    have hs : s.π.app (op q) ≫ δ = s.π.app j := by
      simpa only [Functor.const_map, Category.id_comp] using
        (s.π.naturality (homOfLE hj).op).symm
    rw [← ht, ← Category.assoc, stableInverseCone_fac D t s N stable q hN]
    exact hs
  · intro s m hm
    apply (cancel_mono (t.π.app (op N))).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hm (op N)

variable (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- Evaluation in one degree gives a limiting cone, since every larger diagonal cut is stable. -/
def coneEvalIsLimit (n : ℕ) :
    IsLimit ((HomologicalComplex.eval C (ComplexShape.up ℕ) n).mapCone (cone K)) :=
  stableInverseConeIsLimit
    (diagram K ⋙ HomologicalComplex.eval C (ComplexShape.up ℕ) n)
    ((HomologicalComplex.eval C (ComplexShape.up ℕ) n).mapCone (cone K)) n
    (fun p hp => projection_f_isIso K p n hp)

/-- The original total is the actual inverse limit of its native product prefixes. -/
def coneIsLimit : IsLimit (cone K) :=
  HomologicalComplex.isLimitOfEval (cone K) (coneEvalIsLimit K)

/-- The prefix diagram has a limit constructed from the original total. -/
instance diagram_hasLimit : HasLimit (diagram K) :=
  HasLimit.mk ⟨cone K, coneIsLimit K⟩

/-- The canonical limit comparison retains the original total object. -/
def limitIso : (K.total (ComplexShape.down ℕ)).unop ≅ limit (diagram K) :=
  (coneIsLimit K).conePointUniqueUpToIso (limit.isLimit (diagram K))

/-- Every canonical limit projection is the original actual product-prefix projection. -/
@[reassoc (attr := simp)]
theorem limitIso_hom_π (p : ℕ) :
    (limitIso K).hom ≫ limit.π (diagram K) (op p) = projection K p :=
  IsLimit.conePointUniqueUpToIso_hom_comp (coneIsLimit K)
    (limit.isLimit (diagram K)) (op p)

/-- The inverse limit chart retains the original actual projection to each prefix. -/
@[reassoc (attr := simp)]
theorem limitIso_inv_projection (p : ℕ) :
    (limitIso K).inv ≫ projection K p = limit.π (diagram K) (op p) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (coneIsLimit K)
    (limit.isLimit (diagram K)) (op p)

/-- Original prefix projections jointly detect maps into the total cochain complex. -/
theorem projections_hom_ext {A : CochainComplex C ℕ}
    {f g : A ⟶ (K.total (ComplexShape.down ℕ)).unop}
    (h : ∀ p : ℕ, f ≫ projection K p = g ≫ projection K p) : f = g := by
  apply (coneIsLimit K).hom_ext
  intro p
  exact h p.unop

/-- The canonical limit inverse is determined by the original prefix projection equations. -/
theorem limit_inverse_character {A : CochainComplex C ℕ}
    (f : A ⟶ limit (diagram K)) (g : A ⟶ (K.total (ComplexShape.down ℕ)).unop)
    (h : ∀ p : ℕ, g ≫ projection K p = f ≫ limit.π (diagram K) (op p)) :
    g = f ≫ (limitIso K).inv := by
  apply projections_hom_ext K
  intro p
  rw [Category.assoc, limitIso_inv_projection]
  exact h p

variable {K}
  {L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The limit comparison is natural for the original bicomplex map. -/
@[reassoc]
theorem limitIso_naturality (φ : K ⟶ L) :
    totalMap φ ≫ (limitIso K).hom =
      (limitIso L).hom ≫ limit.map (diagramMap φ) := by
  apply limit.hom_ext
  intro p
  rw [Category.assoc, limitIso_hom_π, Category.assoc, limit.map_π,
    ← Category.assoc, limitIso_hom_π]
  exact projection_naturality φ p.unop

/-- The inverse comparison computes the original total map from the native map of prefix limits. -/
@[reassoc]
theorem limitIso_inv_naturality (φ : K ⟶ L) :
    limit.map (diagramMap φ) ≫ (limitIso K).inv =
      (limitIso L).inv ≫ totalMap φ := by
  apply projections_hom_ext K
  intro p
  rw [Category.assoc, limitIso_inv_projection, limit.map_π, Category.assoc,
    projection_naturality, ← Category.assoc, limitIso_inv_projection]

end HomologicalComplex₂.FirstQuadrantProductPrefix
