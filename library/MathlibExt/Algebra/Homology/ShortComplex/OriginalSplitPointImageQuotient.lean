/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointKernelQuotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The quotient of middle Hom maps by the first-map image

The last-map homomorphism has kernel equal to the first-map image and is surjective through
the section. QuotientAddGroup.quotientKerEquivOfRightInverse identifies its quotient with the endpoint Hom
group.

Let C be preadditive with a zero object, S₁ → S₂ → S₃ a short complex with splitting s, and P
a source object. Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. The symbol x⋆y denotes diagrammatic composition (first x, then y),
matching Lean `x ≫ y`. Put G_{s,P}(x)=x⋆g and Q_s(P)=Hom(P,S₂)/ker G_{s,P}, with class [x]
and endpoint reader ε_{s,P}([x])=x⋆g. This is an endpoint Hom quotient; the homology of the
split row is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

include s in
/-- The last sequence map gives the additive endpoint point map.

\(G_{s,P}:\operatorname{Hom}(P,S_2)\longrightarrow\operatorname{Hom}(P,S_3),\quad
x\longmapsto x\star g\).

Source: derived here. -/
def originalPointLastMap : (P ⟶ S.X₂) →+ (P ⟶ S.X₃) where
  toFun x := x ≫ S.g
  map_zero' := Limits.zero_comp _
  map_add' x y := Preadditive.add_comp _ _ _ _ _ _

include s in
/-- The first sequence map gives the additive first point map.

\(F_{s,P}:\operatorname{Hom}(P,S_1)\longrightarrow\operatorname{Hom}(P,S_2),\quad
a\longmapsto a\star f\).

Source: derived here. -/
def originalPointFirstMap : (P ⟶ S.X₁) →+ (P ⟶ S.X₂) where
  toFun x := x ≫ S.f
  map_zero' := Limits.zero_comp _
  map_add' x y := Preadditive.add_comp _ _ _ _ _ _

/-- The kernel of the last point map is the image of the original first point map.

\(\ker G_{s,P}=\operatorname{im}F_{s,P}\).

Source: derived here. -/
theorem originalPointLastMap_ker_eq_range :
    (originalPointLastMap s P).ker = (originalPointFirstMap s P).range := by
  ext x
  change x ≫ S.g = 0 ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x
  exact originalPoint_kernel_iff_first_lift s P x

/-- The last point map is surjective through the supplied section.

\(G_{s,P}\text{ is surjective}\).

Source: derived here. -/
theorem originalPointLastMap_surjective : Function.Surjective (originalPointLastMap s P) :=
  originalPoint_last_surjective s P

/-- The first isomorphism map reads the endpoint point quotient.

\(\epsilon_{s,P}:Q_s(P)\xrightarrow{\ \sim\ }\operatorname{Hom}(P,S_3),\quad[x]\longmapsto
x\star g\).

Source: derived here. -/
abbrev originalPointQuotientEquiv :
    (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker ≃+ (P ⟶ S.X₃) :=
  QuotientAddGroup.quotientKerEquivOfRightInverse (originalPointLastMap s P)
    (fun x => x ≫ s.s) (originalPoint_section_lift s P)

/-- The quotient equivalence sends an middle point class to its last endpoint.

\(\epsilon_{s,P}([x])=x\star g\).

Source: derived here. -/
theorem originalPointQuotientEquiv_mk (x : P ⟶ S.X₂) :
    originalPointQuotientEquiv s P
      (QuotientAddGroup.mk x : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) = x ≫ S.g := rfl

/-- The supplied section represents every point-quotient inverse class.

\(\epsilon_{s,P}^{-1}(x)=[x\star\sigma]\).

Source: derived here. -/
theorem originalPointQuotientEquiv_symm (x : P ⟶ S.X₃) :
    (originalPointQuotientEquiv s P).symm x =
      (QuotientAddGroup.mk (x ≫ s.s) : (P ⟶ S.X₂) ⧸ (originalPointLastMap s P).ker) := rfl

end CategoryTheory.ShortComplex.Splitting
