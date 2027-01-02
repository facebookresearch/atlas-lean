/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialSectionLifting.Evaluation
public import MathlibExt.AlgebraicTopology.InitialSectionLifting.Extension

/-!
# Boundary lifting for evaluation

A section family on a parameter boundary and a compatible fibre simplex
give precisely the inputs to extension from an initial vertex. Their
extensions lift the original square, including its projection to the
literal pullback fibre.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace MathlibExt.AlgebraicTopology.InitialSectionLifting

open CategoricalCocartesianSections NativeInitialSectionModels

variable {C : Type u} [Category.{v} C] {E A : SSet.{max w v u}}
    {p : E ⟶ SSet.uliftFunctor.{w}.obj (nerve C)} [Quasicategory E]

private lemma of_extension {q : A ⟶ SSet.uliftFunctor.{w}.obj (nerve C)} {x : A _⦋0⦌}
    (ev : SectionFibreEvaluation p q x) (n : ℕ)
    (h : ∀ b : A ⊗ ∂Δ[n].toSSet ⟶ E, b ≫ p = fst _ _ ≫ q → Horizontal p b →
      ∀ a : (Subcomplex.ofSimplex x).toSSet ⊗ Δ[n] ⟶ E,
      Extends p q b (Subcomplex.ι _) a →
      ∃ d : A ⊗ Δ[n] ⟶ E, (Subcomplex.ι _) ▷ _ ≫ d = a ∧ Extends p q b (𝟙 _) d) :
    HasLiftingProperty (boundary n).ι ev.map := by
  constructor
  intro s t sq
  let K := Subcomplex.ofSimplex x
  let u := t ≫ pullback.fst p (SSet.const (baseVertex q x) : Δ[0] ⟶ _)
  have ha : Extends p q (unpack s) K.ι (snd _ _ ≫ u) := by
    constructor
    · unfold u K
      erw [Category.assoc, Category.assoc t, pullback.condition]
      simp only [SSet.comp_const, Subcomplex.ofSimplex_ι, SSet.const_comp]
      rfl
    · unfold u K
      erw [whiskerLeft_snd_assoc, ← Category.assoc (boundary n).ι, ← sq.w,
        Category.assoc s, evaluation_fst]
      rw [← Category.assoc (snd _ _), comp_lift, SSet.comp_const,
        Category.comp_id, Subcomplex.ofSimplex_ι]
      congr 1
    · intro r _
      change IsCocartesianEdge p (u.app _ ((Δ[n] : SSet).σ 0 r))
      rw [SSet.σ_naturality_apply]
      exact isCocartesianEdge_identity p _
  obtain ⟨d, hd, he⟩ := h (unpack s) (unpack_over s) (unpack_horizontal s) _ ha
  have hp := he.over
  rw [Category.id_comp] at hp
  refine ⟨⟨⟨pack d hp he.horizontal, ?_, ?_⟩⟩⟩
  · apply unpack_injective
    rw [unpack_comp, unpack_pack, ← he.boundary, id_whiskerRight, Category.id_comp]
  · apply pullback.hom_ext
    · erw [Category.assoc, evaluation_fst, unpack_pack]
      let y : K.toSSet _⦋0⦌ := ⟨x, Subcomplex.mem_ofSimplex_obj x⟩
      have e := congrArg (lift (SSet.const y) (𝟙 (Δ[n] : SSet)) ≫ ·) hd
      rw [lift_whiskerRight_assoc, SSet.const_comp, lift_snd_assoc, Category.id_comp] at e
      exact e
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Evaluation at an initial object of a small indexing category lifts
every simplicial boundary for an inner fibration from a quasicategory
to a lifted ordinary nerve, given transports over the images of the
arrows out of that object. -/
public lemma evaluation_lifts [InnerFibration p] {J : Type} [Category.{0} J]
    {o : J} (ho : IsInitial o)
    {q : SSet.uliftFunctor.{max w v u}.obj (nerve J) ⟶ SSet.uliftFunctor.{w}.obj (nerve C)}
    (ev : SectionFibreEvaluation p q (ULift.up (ComposableArrows.mk₀ o)))
    (hl : ∀ s : (SSet.uliftFunctor.{max w v u}.obj (nerve J)) _⦋1⦌, s.down.left = o →
      Transports p (q.app _ s)) (n : ℕ) :
    HasLiftingProperty (boundary n).ι ev.map :=
  of_extension ev n (extend_at_initial p ho q hl)

end MathlibExt.AlgebraicTopology.InitialSectionLifting
