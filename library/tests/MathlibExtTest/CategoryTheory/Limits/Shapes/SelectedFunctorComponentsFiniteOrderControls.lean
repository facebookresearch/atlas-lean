/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.NormSelectedFunctorComponentIsomorphisms
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Selected coefficient isomorphisms without a global functor isomorphism

The ordered category Fin2 has its bottom object zero. The native bottom
constant functor has a natural transformation to the identity functor.
Its component at one is not invertible, so the global transformation is
not an isomorphism. A diagram supported at zero nevertheless sees only
invertible components and earns the actual mapped-limit coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.SelectedFunctorComponentsFiniteOrderControls

/-- **The original finite ordered category is the two-object interval.**
Let \(C=\mathrm{Fin}\,2\) with its native order category. Its objects are
\(0,1\), and there is a morphism \(0\to1\) but no inverse morphism.
This uses the original preorder category rather than an assumed comparison model.

Source: derived here.
-/
abbrev C := Fin 2

/-- **The bottom coefficient functor is the actual constant-zero object functor.**
For the ordered category \(C=\mathrm{Fin}\,2\), let \(F:C\to C\)
be constant at the bottom object \(0\). Every structure morphism maps to
the native identity of \(0\). No coefficient isomorphism is supplied.

Source: derived here.
-/
abbrev bottomFunctor : C ⥤ C := (Functor.const C).obj (0 : C)

/-- **The bottom-to-identity coefficient is an original natural transformation.**
For \(C=\mathrm{Fin}\,2\), \(F\) constant at \(0\), and \(G=1_C\),
let \(\tau:F\to G\) have components the native arrows \(0\to c\).
All naturality squares commute because the order category is thin.

Source: derived here.
-/
def bottomToIdentity : bottomFunctor ⟶ 𝟭 C where
  app c := homOfLE (by exact Fin.zero_le c)
  naturality := by intro c c' f; exact Subsingleton.elim _ _

/-- **The original coefficient is invertible at the bottom object.**
For the ordered two-object category, \(\tau_0:0\to0\) is the native identity
and hence invertible. Thinness identifies that actual component with identity.

Source: derived here.
-/
theorem bottomToIdentity_zero_isIso : IsIso (bottomToIdentity.app (0 : C)) := by
  have h : bottomToIdentity.app (0 : C) = 𝟙 (0 : C) := Subsingleton.elim _ _
  rw [h]
  infer_instance

/-- **The original coefficient is not invertible at the upper object.**
For the ordered category \(C=\mathrm{Fin}\,2\), the actual component
\(\tau_1:0\to1\) is not invertible. Native invertibility in a partial-order
category would force \(0=1\), which is false in the original finite interval.

Source: derived here.
-/
theorem bottomToIdentity_one_not_isIso : ¬ IsIso (bottomToIdentity.app (1 : C)) := by
  intro h
  have he : (0 : C) = 1 := (PartialOrder.isIso_iff_eq _).1 h
  exact (by decide : (0 : C) ≠ 1) he

/-- **The actual coefficient transformation is globally not an isomorphism.**
For \(F\) constant at zero in \(C=\mathrm{Fin}\,2\) and \(G=1_C\),
\(\tau:F\to G\) is not a natural isomorphism. A global isomorphism would
make its actual upper component invertible, contradicting the native order test.

Source: derived here.
-/
theorem bottomToIdentity_not_isIso : ¬ IsIso bottomToIdentity := by
  intro h
  letI := h
  apply bottomToIdentity_one_not_isIso
  infer_instance

/-- **An original diagram supported at the bottom sees only invertible components.**
Let \(J\) be any category and \(A:J\to C\) constant at \(0\), with
\(C=\mathrm{Fin}\,2\). Every original selected component \(\tau_{A(j)}\)
is invertible, although the global transformation \(\tau\) is not.
The proof uses only the original bottom component and actual support of \(A\).

Source: derived here.
-/
theorem constantBottom_selected_components {J : Type*} [Category* J] :
    ∀ j : J, IsIso (bottomToIdentity.app (((Functor.const J).obj (0 : C)).obj j)) := by
  intro j
  exact bottomToIdentity_zero_isIso

/-- **The actual mapped-limit coefficient is invertible despite global failure.**
Let \(J\) be any category, \(A:J\to\mathrm{Fin}\,2\) constant at zero,
\(F\) the bottom constant functor, and \(G=1_C\). Assume only the two
actual mapped limits exist. Then
\[\lim(A\tau):\lim(AF)\xrightarrow{\sim}\lim(AG),\qquad \tau\text{ not globally iso}.\]
The selected-component theorem earns the actual limit isomorphism from
\(\tau_{A(j)}\), while the original upper component proves global failure.
No expected limit map is used as a premise.

Source: derived here.
-/
theorem constantBottom_actualLimit_selected_success {J : Type*} [Category* J]
    [HasLimit (((Functor.const J).obj (0 : C)) ⋙ bottomFunctor)]
    [HasLimit (((Functor.const J).obj (0 : C)) ⋙ 𝟭 C)] :
    IsIso (limMap (Functor.whiskerLeft ((Functor.const J).obj (0 : C))
      bottomToIdentity)) ∧ ¬ IsIso bottomToIdentity := by
  refine ⟨?_, bottomToIdentity_not_isIso⟩
  exact actualLimit_selected_functor_components_isIso ((Functor.const J).obj (0 : C))
    bottomToIdentity constantBottom_selected_components

/-- **An empty original diagram has no selected coefficient restrictions.**
Let \(J\) be an empty category and \(A:J\to\mathrm{Fin}\,2\) constant at zero.
The hypothesis that every original component \(\tau_{A(j)}\) is invertible
holds vacuously. It imposes no condition on the coefficient at a limit object.

Source: derived here.
-/
theorem empty_selected_components {J : Type*} [Category* J] [IsEmpty J] :
    ∀ j : J, IsIso (bottomToIdentity.app (((Functor.const J).obj (0 : C)).obj j)) := by
  intro j
  exact isEmptyElim j

/-- **The actual chosen limit of the empty original diagram is the upper object.**
Let \(J\) be an empty category and \(A:J\to C=\mathrm{Fin}\,2\) constant at zero.
If its actual native limit exists, then \(\lim A=1\). Native emptiness makes
the chosen cone point terminal. Its morphism from the upper object proves
\(1\le\lim A\), forcing the original finite-order equality.
No terminal or limit model is supplied as an output hypothesis.

Source: derived here.
-/
theorem emptyDiagram_actualLimit_eq_one {J : Type*} [Category* J] [IsEmpty J]
    [HasLimit ((Functor.const J).obj (0 : C))] :
    limit ((Functor.const J).obj (0 : C)) = (1 : C) := by
  let A := (Functor.const J).obj (0 : C)
  have hT : IsTerminal (limit A) :=
    (isLimitEquivIsTerminalOfIsEmpty (limit.cone A)).toFun (limit.isLimit A)
  have hle : (1 : C) ≤ limit A := leOfHom (hT.from (1 : C))
  have hbound := (limit A).isLt
  apply Fin.ext
  change (limit A).val = 1
  omega

/-- **Vacuous selected components do not ensure the limit-object coefficient is invertible.**
Let \(J\) be an empty category, \(A:J\to\mathrm{Fin}\,2\) constant at zero,
and suppose its actual limit exists. Every original selected \(\tau_{A(j)}\)
is invertible, yet \(\tau_{\lim A}\) is not. The actual limit is the upper
object and its coefficient is the already proved noninvertible \(0\to1\).
This explains the distinct limit-object structural hypothesis in the
native post-map reflection theorem.

Source: derived here.
-/
theorem emptyDiagram_selected_success_limit_component_failure
    {J : Type*} [Category* J] [IsEmpty J]
    [HasLimit ((Functor.const J).obj (0 : C))] :
    (∀ j : J, IsIso (bottomToIdentity.app (((Functor.const J).obj (0 : C)).obj j))) ∧
      ¬ IsIso (bottomToIdentity.app (limit ((Functor.const J).obj (0 : C)))) := by
  refine ⟨empty_selected_components, ?_⟩
  rw [emptyDiagram_actualLimit_eq_one]
  exact bottomToIdentity_one_not_isIso

end MathlibExtTest.SelectedFunctorComponentsFiniteOrderControls
