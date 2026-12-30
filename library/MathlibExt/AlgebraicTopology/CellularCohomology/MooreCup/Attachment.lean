/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The degree-two Moore attachment as a simplicial map

Collapse the boundary of the triangle. On the tetrahedron boundary take faces zero and two
to the triangle generator and collapse faces one and three. Restrictions agree on all
intersections since every proper face of the triangle was collapsed.
-/

public noncomputable section

open CategoryTheory Limits SimplexCategory Opposite
open scoped Simplicial BigOperators

namespace MooreCup.Attachment

abbrev point : SSet.{0} := (Functor.const _).obj PUnit

def collapse (X : SSet.{0}) : X ⟶ point :=
  (Functor.isTerminalConst _ Types.isTerminalPUnit).from X

abbrev sphere (n : ℕ) : SSet.{0} := pushout (SSet.boundary n).ι (collapse (∂Δ[n] : SSet))

abbrev disk (n : ℕ) : Δ[n] ⟶ sphere n := pushout.inl _ _
abbrev base (n : ℕ) : point ⟶ sphere n := pushout.inr _ _

abbrev triangle {m : SimplexCategory} (f : m ⟶ ⦋2⦌) :=
  (disk 2).app (op m) (SSet.stdSimplex.objEquiv.symm f)

abbrev vertex (m : SimplexCategory) := (base 2).app (op m) PUnit.unit

private lemma kills {m} (f : m ⟶ ⦋2⦌) (hf : ¬Function.Surjective f.toOrderHom) :
    triangle f = vertex m := by
  exact congrFun (congrArg (fun v : (∂Δ[2] : SSet) ⟶ sphere 2 => (v.app (op m) : _ → _))
    pushout.condition) ⟨SSet.stdSimplex.objEquiv.symm f,hf⟩

private def value {m} (i : Fin 4) (f : m ⟶ ⦋2⦌) :=
  if i = 0 ∨ i = 2 then triangle f else vertex m

private lemma missing {m} {i j : Fin 4} (hij : i ≠ j) (f q : m ⟶ ⦋2⦌)
    (e : f ≫ δ i = q ≫ δ j) : ¬Function.Surjective f.toOrderHom := by
  intro hf; obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨v,hv⟩ := hf t
  have H := congrArg (fun w : m ⟶ ⦋3⦌ => w.toOrderHom v) e
  change i.succAbove (f.toOrderHom v) = j.succAbove (q.toOrderHom v) at H
  rw [hv,ht] at H; exact Fin.succAbove_ne _ _ H.symm

private lemma agree {m} {i j : Fin 4} (f q : m ⟶ ⦋2⦌) (e : f ≫ δ i = q ≫ δ j) :
    value i f = value j q := by
  by_cases hij : i = j
  · subst j; rw [(cancel_mono (δ i)).mp e]
  · simp [value, kills f (missing hij f q e), kills q (missing (Ne.symm hij) q f e.symm)]

private def facet {m} (x : (∂Δ[3] : SSet.{0}).obj (op m)) :
    {v : Fin 4 × (m ⟶ ⦋2⦌) // SSet.stdSimplex.objEquiv x.val = v.2 ≫ δ v.1} := by
  let h := eq_comp_δ_of_not_surjective (SSet.stdSimplex.objEquiv x.val) x.property
  exact ⟨(h.choose,h.choose_spec.choose),h.choose_spec.choose_spec⟩

private def image {m} (x : (∂Δ[3] : SSet.{0}).obj (op m)) := value (facet x).val.1 (facet x).val.2

private lemma image_read {m} (x : (∂Δ[3] : SSet.{0}).obj (op m)) (i : Fin 4) (f : m ⟶ ⦋2⦌)
    (h : SSet.stdSimplex.objEquiv x.val = f ≫ δ i) : image x = value i f :=
  agree _ _ ((facet x).property.symm.trans h)

/-- **A two-face simplicial attaching map for the degree-two Moore cell.** Collapse the
boundary of the standard triangle to a vertex. There is a simplicial map from the boundary
of the tetrahedron to this quotient which maps faces zero and two by the triangle quotient
and sends faces one and three to the basepoint. It is defined on all simplices and respects
all face and degeneracy operators.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed p. 307, for the degree-two attachment.
The tetrahedral representative is derived here. -/
def fold : (∂Δ[3] : SSet.{0}) ⟶ sphere 2 where
  app _ := ↾image
  naturality {a b} g := by
    ext x; let i := (facet x).val.1; let f := (facet x).val.2
    change image ((∂Δ[3] : SSet).map g x) = (sphere 2).map g (image x)
    rw [image_read _ i (g.unop ≫ f) (by change g.unop ≫ SSet.stdSimplex.objEquiv x.val = _
                                        rw [(facet x).property, Category.assoc]),
      image_read x i f (facet x).property]
    unfold value; split_ifs
    · exact ConcreteCategory.congr_hom ((disk 2).naturality g)
        (SSet.stdSimplex.objEquiv.symm f)
    · exact ConcreteCategory.congr_hom ((base 2).naturality g) PUnit.unit

lemma fold_face (i : Fin 4) : SSet.boundary.ι i ≫ fold =
    if i = 0 ∨ i = 2 then disk 2 else collapse Δ[2] ≫ base 2 := by
  ext m x; change image ((SSet.boundary.ι i).app _ x) = _
  rw [image_read _ i (SSet.stdSimplex.objEquiv x) rfl]; unfold value
  split_ifs <;> rfl

abbrev moore : SSet.{0} := pushout fold (SSet.boundary 3).ι

/-- **The folded tetrahedron has cellular incidence two, with positive sign.** Evaluation
of the alternating simplicial boundary against any integer functional on the triangle
quotient vanishing on its basepoint gives twice the functional's value on the triangle.
Both active faces have positive boundary sign; the two odd faces have zero evaluation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed p. 307, for the attaching degree; the
signed simplicial calculation is derived here. -/
theorem fold_incidence (w : (sphere 2) _⦋2⦌ → ℤ) (h : w (vertex ⦋2⦌) = 0) :
    (∑ i : Fin 4, (-1 : ℤ)^i.val * w (SSet.yonedaEquiv (SSet.boundary.ι i ≫ fold))) =
      2 * w (triangle (𝟙 ⦋2⦌)) := by
  have H (i : Fin 4) : SSet.yonedaEquiv (SSet.boundary.ι i ≫ fold) = value i (𝟙 _) := by
    rw [fold_face]; unfold value; split_ifs <;> rfl
  simp [H, value, Fin.sum_univ_succ, h]; ring

end MooreCup.Attachment
