/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.Adjointable
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Regular operators on right C-star modules

This file defines a domain-aware carrier for regular operators.  A partial
operator and its adjoint are mutually maximal adjoints, both domains are
dense, and the literal partial range of `1 + T* T` is dense.  Mutual
maximality records `T = T**` and therefore closedness; right-module linearity
is deliberately not stored as a field.

The carrier and its right-linearity theorems need neither completeness of E nor a
`StarOrderedRing` structure on Bᵐᵒᵖ; the Hilbert C-star-module setting (complete E with
the compatible C-star-positive order) of the standard definition is the special case.
Both are assumed only where the adjointable endomorphisms must form a C-star algebra.
-/

@[expose] public section

open Set
open scoped RightActions

namespace CStarModule

universe uB uE

variable {B : Type uB} {E : Type uE}
variable [NonUnitalCStarAlgebra B] [PartialOrder Bᵐᵒᵖ]

section Carrier

variable [AddCommGroup E] [Module ℂ E]

/-- **Complex-linear partial endomorphism.**

A complex-linear partial endomorphism of E whose domain is a complex submodule.
No density assumption or norm is imposed on this carrier.
-/
abbrev PartialOperator := E →ₗ.[ℂ] E

variable [SMul Bᵐᵒᵖ E] [Norm E] [CStarModule Bᵐᵒᵖ E]

/-- `S` is the maximal adjoint of `T`: its domain is exactly the vectors
admitting an adjoint witness, and its action is that unique witness. -/
def IsMaximalAdjoint (T S : PartialOperator (E := E)) : Prop :=
  (∀ y : E, y ∈ S.domain ↔
    ∃! z : E, ∀ x : T.domain,
      rightInner (B := B) (T x) y = rightInner (B := B) (x : E) z) ∧
  ∀ (y : S.domain) (x : T.domain),
    rightInner (B := B) (T x) (y : E) =
      rightInner (B := B) (x : E) (S y)

end Carrier

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
  [CStarModule Bᵐᵒᵖ E]

/-- A closed regular operator with its maximal adjoint.  Mutual maximality is
the domain-aware equality `T = T**`. Completeness of E is not required; regular
operators on Hilbert C-star modules (complete E) are the special case. -/
structure RegularOperator where
  /-- The original partial operator. -/
  toPartial : PartialOperator (E := E)
  /-- Its maximal adjoint. -/
  adjoint : PartialOperator (E := E)
  /-- The selected partial map is maximal as the adjoint of `toPartial`. -/
  adjoint_maximal : IsMaximalAdjoint (B := B) toPartial adjoint
  /-- The original map is the maximal adjoint of `adjoint`. -/
  doubleAdjoint_maximal : IsMaximalAdjoint (B := B) adjoint toPartial
  /-- The domain of `T` is dense. -/
  dense_domain : Dense (toPartial.domain : Set E)
  /-- The domain of `T*` is dense. -/
  dense_adjointDomain : Dense (adjoint.domain : Set E)
  /-- The partial range of `1 + T* T` is dense. -/
  dense_one_add_adjoint_comp_range : Dense
    {z : E | ∃ (x : E) (hx : x ∈ toPartial.domain)
      (hTx : toPartial ⟨x, hx⟩ ∈ adjoint.domain),
      z = x + adjoint ⟨toPartial ⟨x, hx⟩, hTx⟩}

namespace RegularOperator

/-- Let B be a nonunital C-star algebra with a partial order on Bᵐᵒᵖ, and let E be a
normed complex right C-star module over B (neither completeness nor a compatible
C-star-positive order is needed). Two vectors `z` and
`w` of E are equal if `⟪u, z⟫ = ⟪u, w⟫` for every `u` in the (dense) domain of the
adjoint `T*` of the regular operator `T`. -/
private lemma ext_of_rightInner_adjointDomain (T : RegularOperator (B := B) (E := E))
    {z w : E}
    (h : ∀ u : T.adjoint.domain,
      rightInner (B := B) (u : E) z = rightInner (B := B) (u : E) w) :
    z = w := by
  -- continuity from the order-free polarization bound `norm_rightInner_le_four_mul`
  have hcont : ∀ y : E, Continuous fun x : E => rightInner (B := B) x y := fun y =>
    AddMonoidHomClass.continuous_of_bound
      (AddMonoidHom.mk' (fun x : E => rightInner (B := B) x y)
        (fun a b => rightInner_add_left (B := B) a b y))
      (4 * ‖y‖) (fun x => by
        change ‖rightInner (B := B) x y‖ ≤ 4 * ‖y‖ * ‖x‖
        exact (norm_rightInner_le_four_mul (B := B) x y).trans_eq (by ring))
  apply CStarModule.ext_rightInner (B := B)
  intro v
  have hContinuous := Continuous.ext_on T.dense_adjointDomain (hcont z) (hcont w)
    (fun u hu => h ⟨u, hu⟩)
  exact congrFun hContinuous v

/-- Let B be a nonunital C-star algebra with a partial order on Bᵐᵒᵖ, and let E be a
normed complex right C-star module over B. For a regular operator `T` on E,
`u ∈ dom(T*)`, `x ∈ dom(T)` and `b ∈ B`, the adjoint relation
`⟪T* u, x <• b⟫ = ⟪u, T x <• b⟫` holds. -/
private lemma rightInner_adjoint_right_smul (T : RegularOperator (B := B) (E := E))
    (u : T.adjoint.domain) (x : T.toPartial.domain) (b : B) :
    rightInner (B := B) (T.adjoint u) ((x : E) <• b) =
      rightInner (B := B) (u : E) (T.toPartial x <• b) := by
  simp only [rightInner_right_smul]
  exact congrArg (· * b) (T.doubleAdjoint_maximal.2 x u)

/-- **Right-action stability of a regular operator's domain.**

Let B be a nonunital C-star algebra with a partial order on Bᵐᵒᵖ, and let T be a
regular operator on a normed complex right C-star module E. Neither completeness of E
nor a compatible C-star-positive order on Bᵐᵒᵖ is needed; the Hilbert C-star-module
setting is the special case. If x∈dom(T), then x<•b∈dom(T) for every b∈B.
-/
theorem mem_domain_right_smul (T : RegularOperator (B := B) (E := E))
    {x : E} (hx : x ∈ T.toPartial.domain) (b : B) :
    x <• b ∈ T.toPartial.domain := by
  apply (T.doubleAdjoint_maximal.1 (x <• b)).2
  have hWitness : ∀ u : T.adjoint.domain,
      rightInner (B := B) (T.adjoint u) (x <• b) =
        rightInner (B := B) (u : E)
          (T.toPartial ⟨x, hx⟩ <• b) :=
    fun u => T.rightInner_adjoint_right_smul u ⟨x, hx⟩ b
  refine ⟨T.toPartial ⟨x, hx⟩ <• b, hWitness, ?_⟩
  intro z hz
  exact T.ext_of_rightInner_adjointDomain
    (fun u => (hz u).symm.trans (hWitness u))

/-- **Right-linearity of a regular operator.**

Let B be a nonunital C-star algebra with a partial order on Bᵐᵒᵖ, and let T be a
regular operator on a normed complex right C-star module E. Neither completeness of E
nor a compatible C-star-positive order on Bᵐᵒᵖ is needed; the Hilbert C-star-module
setting is the special case. For x∈dom(T) and b∈B, T(x<•b)=T(x)<•b, with domain
membership given by right-action stability.
-/
theorem map_right_smul (T : RegularOperator (B := B) (E := E))
    (x : T.toPartial.domain) (b : B) :
    T.toPartial
        ⟨(x : E) <• b, T.mem_domain_right_smul x.2 b⟩ =
      T.toPartial x <• b := by
  apply T.ext_of_rightInner_adjointDomain
  intro u
  calc
    rightInner (B := B) (u : E)
        (T.toPartial
          ⟨(x : E) <• b, T.mem_domain_right_smul x.2 b⟩) =
        rightInner (B := B) (T.adjoint u) ((x : E) <• b) :=
      (T.doubleAdjoint_maximal.2
        ⟨(x : E) <• b, T.mem_domain_right_smul x.2 b⟩ u).symm
    _ = rightInner (B := B) (u : E) (T.toPartial x <• b) :=
      T.rightInner_adjoint_right_smul u x b

variable [CompleteSpace E] [StarOrderedRing Bᵐᵒᵖ]

/-- Positivity in the canonical spectral order on the adjointable
endomorphism C-star algebra. -/
def IsSpectrallyNonnegative
    (T : AdjointableOperator.End B E) : Prop :=
  @LE.le (AdjointableOperator.End B E)
    (CStarAlgebra.spectralOrder (AdjointableOperator.End B E)).toLE 0 T

/-- **Bounded-transform data and their domains.**

Let B be a nonunital C-star algebra,
and let T be a regular operator on a complete complex right C-star module E. The data
record positive adjointable h and l, their bijections onto dom(T) and dom(T*), and an
adjointable F extending Th, with F* extending T*l. The squared-inverse fields express
(1+T*T)h²=id and (1+TT*)l²=id on the specified domains.

The formulas h=(1+T*T)⁻¹/², l=(1+TT*)⁻¹/² and F=Th are from B. Blackadar,
*K-Theory for Operator Algebras*, 2nd ed., §13.3, especially Proposition 13.3.2.
This structure records operators satisfying these conditions; it does not construct
bounded-transform data for every regular operator.
-/
structure BoundedTransformData (T : RegularOperator (B := B) (E := E)) where
  /-- The bounded extension of `(1 + T* T)⁻¹/²`. -/
  h : AdjointableOperator.End B E
  /-- The bounded extension of `(1 + T T*)⁻¹/²`. -/
  l : AdjointableOperator.End B E
  /-- The bounded transform extending `T h`. -/
  F : AdjointableOperator.End B E
  h_nonnegative : IsSpectrallyNonnegative h
  l_nonnegative : IsSpectrallyNonnegative l
  h_mem_domain : ∀ x, h x ∈ T.toPartial.domain
  l_mem_adjointDomain : ∀ x, l x ∈ T.adjoint.domain
  h_parametrizes_domain : ∀ (y : E), y ∈ T.toPartial.domain →
    ∃! x : E, h x = y
  l_parametrizes_adjointDomain : ∀ (y : E), y ∈ T.adjoint.domain →
    ∃! x : E, l x = y
  F_extends_Th : ∀ x, T.toPartial ⟨h x, h_mem_domain x⟩ = F x
  Fstar_extends_Tstar_l : ∀ x,
    T.adjoint ⟨l x, l_mem_adjointDomain x⟩ = F.adjointOperator x
  h_squared_inverse : ∀ x,
    ∃ hy : h (h x) ∈ T.toPartial.domain,
      ∃ hTy : T.toPartial ⟨h (h x), hy⟩ ∈ T.adjoint.domain,
        h (h x) + T.adjoint ⟨T.toPartial ⟨h (h x), hy⟩, hTy⟩ = x
  l_squared_inverse : ∀ x,
    ∃ hy : l (l x) ∈ T.adjoint.domain,
      ∃ hTy : T.adjoint ⟨l (l x), hy⟩ ∈ T.toPartial.domain,
        l (l x) + T.toPartial ⟨T.adjoint ⟨l (l x), hy⟩, hTy⟩ = x

end RegularOperator

end CStarModule
