/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.FreePath

/-!
# The endpoint fibration of a Kan complex

Restriction to the boundary of the interval is a fibration by the pushout-product theorem.
Every simplex of that boundary is constant at one of its two vertices, so its internal
mapping space represents a pair of maps.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits HomotopicalAlgebra Simplicial
open scoped SSet.modelCategoryQuillen

namespace SSet.FreePath

local notation "B" => (∂Δ[1] : SSet)

private def vertex (i : Fin 2) : B _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 1]; trivial⟩

private abbrev coord {d : SimplexCategoryᵒᵖ} (s : (B).obj d) := stdSimplex.asOrderHom s.val

private lemma constant_boundary {d : SimplexCategoryᵒᵖ} (s : (B).obj d) (j : Fin (d.unop.len + 1)) :
    coord s j = coord s 0 := by
  by_contra h
  apply s.property
  intro k
  by_cases hk : k = coord s j
  · exact ⟨j, hk.symm⟩
  · exact ⟨0, by change coord s 0 = k; omega⟩

private lemma eq_vertex {d : SimplexCategoryᵒᵖ} (s : (B).obj d) :
    s = (SSet.const (X := B) (vertex (coord s 0))).app d s := by
  apply Subtype.ext
  exact stdSimplex.ext _ _ (constant_boundary s)

variable (Y : SSet.{u})

private def selectEndpoint : B ⊗ (Y ⨯ Y) ⟶ Y where
  app d := ↾fun z => if coord z.1 0 = 0 then (prod.fst : Y ⨯ Y ⟶ Y).app d z.2
    else (prod.snd : Y ⨯ Y ⟶ Y).app d z.2
  naturality {d e} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, y⟩
    change (if coord s (r.unop 0) = 0 then _ else _) = Y.map r (if coord s 0 = 0 then _ else _)
    rw [constant_boundary s (r.unop 0)]
    split
    · exact (prod.fst : Y ⨯ Y ⟶ Y).naturality_apply r y
    · exact (prod.snd : Y ⨯ Y ⟶ Y).naturality_apply r y

private def boundaryPair : (ihom B).obj Y ⟶ Y ⨯ Y :=
  prod.lift (evaluate Y (vertex 0)) (evaluate Y (vertex 1))

private lemma boundaryPair_iso : IsIso (boundaryPair Y) := by
  refine ⟨⟨curry (selectEndpoint Y), ?_, ?_⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨s, p⟩
    have evalAt (i : Fin 2) (hs : coord s 0 = i) :
        (evaluate Y (vertex i)).app d p = ((ihom.ev B).app Y).app d (s, p) := by
      apply congrArg (fun v => ((ihom.ev B).app Y).app d (v, p))
      exact (hs ▸ eq_vertex s).symm
    change (if coord s 0 = 0 then ((boundaryPair Y ≫ prod.fst).app d) p
      else ((boundaryPair Y ≫ prod.snd).app d) p) = _
    simp only [boundaryPair, prod.lift_fst, prod.lift_snd]
    split
    · exact evalAt 0 ‹_›
    · apply evalAt 1
      have h : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
      exact h _ ‹_›
  · apply prod.hom_ext
    · rw [Category.assoc, boundaryPair, prod.lift_fst, comp_evaluate, uncurry_curry]; rfl
    · rw [Category.assoc, boundaryPair, prod.lift_snd, comp_evaluate, uncurry_curry]; rfl

/-- The endpoint pair of the simplicial path space of a Kan complex is a Kan fibration. -/
theorem endpoints_fibration [KanComplex Y] : modelCategoryQuillen.J.rlp
    (prod.lift (evaluate (A := Δ[1]) Y (stdSimplex.obj₀Equiv.symm 0))
      (evaluate Y (stdSimplex.obj₀Equiv.symm 1))) := by
  have he (i : Fin 2) : (pre ∂Δ[1].ι).app Y ≫ evaluate Y (vertex i) =
      evaluate Y (stdSimplex.obj₀Equiv.symm i) := by
    rw [comp_evaluate, uncurry_pre]
    rfl
  have hp : (pre ∂Δ[1].ι).app Y ≫ boundaryPair Y = _ :=
    Limits.prod.comp_lift _ _ _
  rw [he, he] at hp
  rw [← hp, ← modelCategoryQuillen.fibration_iff]
  have hi : IsIso (boundaryPair Y) := boundaryPair_iso Y
  infer_instance

end SSet.FreePath
