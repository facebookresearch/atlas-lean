/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Representatives for arrows and triangles over a lifted nerve

The path quotient maps to the quotient of edges. This suffices to
realize equalities of composites with the three representatives fixed.
A map to a lifted nerve also gives an ordinary functor on the quotient.
-/

open CategoryTheory SSet Opposite
open scoped Simplicial

universe u v w

namespace MathlibExt.AlgebraicTopology.NerveLocalization

open SSet.HomotopyCategory

section

variable {E : SSet.{u}} [Quasicategory E] {x y z : E _⦋0⦌}

/-- Every homotopy category arrow in a quasicategory is represented by
an edge, by `HomotopyCategory.hom_rec` and `Edge.compStruct`. -/
public theorem exists_edge (f : mk x ⟶ mk y) : ∃ e : E.Edge x y, homMk e = f := by
  refine SSet.HomotopyCategory.hom_rec (motive := fun {a b} g =>
    ∃ e : E.Edge (objEquiv a) (objEquiv b), homMk e = g) ?_ ?_ f
  · exact fun e => ⟨e, rfl⟩
  · rintro _ _ _ _ _ ⟨e, rfl⟩ ⟨d, rfl⟩
    exact ⟨e.comp d, (homMk_comp_homMk (e.compStruct d)).symm⟩

/-- In a quasicategory, a composite equality for three fixed edges has a
witness triangle by `Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac`. -/
public theorem exists_triangle {e : E.Edge x y} {f : E.Edge y z} {g : E.Edge x z}
    (h : homMk e ≫ homMk f = homMk g) : Nonempty (Edge.CompStruct e f g) := by
  let F : E.HomotopyCategory ⥤ ((truncation 2).obj E).HomotopyCategory₂ :=
    Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
      (fun d => Truncated.HomotopyCategory₂.homMk d) (fun _ => rfl)
      (fun t => t.homotopyCategory₂_fac)
  have hf {a b : E _⦋0⦌} (d : E.Edge a b) :
      F.map (homMk d) = Truncated.HomotopyCategory₂.homMk d.toTruncated := Category.id_comp _
  have eq := congrArg F.map h
  rw [F.map_comp, hf, hf, hf] at eq
  exact ⟨.ofTruncated (.ofHomotopyCategory₂Fac eq)⟩

end

variable {C : Type u} [Category.{v} C] {E : SSet.{max w v u}}
    (p : E ⟶ SSet.uliftFunctor.{w}.obj (nerve C))

/-- The ordinary edge obtained by projecting a specified edge along a
simplicial map to the universe lift of a nerve. -/
@[expose] public def projectEdge {x y : E _⦋0⦌} (e : E.Edge x y) :
    (nerve C).Edge (p.app _ x).down (p.app _ y).down :=
  .mk (p.app _ e.edge).down
    (congrArg ULift.down ((δ_naturality_apply p 1 e.edge).symm.trans (congrArg (p.app _) e.src_eq)))
    (congrArg ULift.down ((δ_naturality_apply p 0 e.edge).symm.trans (congrArg (p.app _) e.tgt_eq)))

/-- The ordinary functor determined by a simplicial map to a lifted nerve.
Its arrow map uses `nerve.homEquiv` on projected edges. -/
@[expose] public def baseFunctor : E.HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj E)
    (fun x => nerveEquiv (p.app _ x).down)
    (fun d => nerve.homEquiv (projectEdge p (Edge.ofTruncated d)))
    (fun x => by
      have hi : projectEdge p (.id x) = .id _ := Edge.ext (congrArg ULift.down
        (σ_naturality_apply p 0 x))
      exact (congrArg nerve.homEquiv hi).trans (nerve.homEquiv_id _))
    (fun {x y z a b c} h => by
      let t := Edge.CompStruct.ofTruncated h
      refine nerve.homEquiv_comp (Edge.CompStruct.mk (p.app _ t.simplex).down ?_ ?_ ?_)
      · exact congrArg ULift.down
          ((δ_naturality_apply p 2 t.simplex).symm.trans (congrArg (p.app _) t.d₂))
      · exact congrArg ULift.down
          ((δ_naturality_apply p 0 t.simplex).symm.trans (congrArg (p.app _) t.d₀))
      · exact congrArg ULift.down
          ((δ_naturality_apply p 1 t.simplex).symm.trans (congrArg (p.app _) t.d₁)))

/-- The base functor takes an edge class to the ordinary arrow of
its projected edge. -/
public lemma baseFunctor_map {x y : E _⦋0⦌} (e : E.Edge x y) :
    (baseFunctor p).map (homMk e) = nerve.homEquiv (projectEdge p e) :=
  Category.id_comp _

/-- The one-simplex of the image arrow is exactly the projected simplex,
including both endpoints. -/
public lemma baseFunctor_mk₁ {x y : E _⦋0⦌} (e : E.Edge x y) :
    ComposableArrows.mk₁ ((baseFunctor p).map (homMk e)) = (p.app _ e.edge).down := by
  erw [baseFunctor_map, nerve.mk₁_homEquiv_apply]
  exact ComposableArrows.mk₁_hom _

end MathlibExt.AlgebraicTopology.NerveLocalization
