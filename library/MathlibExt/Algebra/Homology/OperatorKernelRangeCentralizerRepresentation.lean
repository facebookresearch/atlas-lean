/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorCanonicalCentralizerCoefficientMaps
public import MathlibExt.Algebra.Homology.OperatorExactDiagramIdentityAndInverse

/-!
# The canonical operator centralizer acts faithfully on its native kernel/range diagram

Native End.asHom and the original coefficient middle component earn a
faithful ring homomorphism. Its multiplication retains native reversed
End composition; all additive laws use the constructed coefficient hom.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F : J ⥤ ModuleCat.{vM} R}

/-- **The canonical centralizer has an earned ring action on the native kernel/range diagram.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For a ring \(R\), \(F:J\to\mathrm{Mod}_R\), and \(b\in\operatorname{End}F\),
the map \(\rho_{\mathrm{KR}}:\operatorname{Cent}(\{b\})\to
\operatorname{End}(\mathrm{KR}(F,b))\) sends the actual coefficient to its
published native sequence map. Identity, multiplication and addition are earned.

Source: derived here.
-/
def kernelRangeCentralizerRepresentation (b : End F) :
    Subring.centralizer ({b} : Set (End F)) →+*
      End (kernelRangeSequenceDiagram F b.asHom) := by
  let A := (End.addEquiv (X := kernelRangeSequenceDiagram F b.asHom)).symm.toAddMonoidHom.comp
    ((kernelRangeIntertwinerAddMonoidHom b.asHom b.asHom).comp
      (canonicalCentralizerIntertwinerAddMonoidHom b))
  exact
    { toFun := A
      map_zero' := A.map_zero
      map_add' := A.map_add
      map_one' := by
        apply End.homEquiv.injective
        change kernelRangeDiagramIntertwiner b.asHom b.asHom (𝟙 F) _ = 𝟙 _
        exact kernelRangeDiagramIntertwiner_id b.asHom
      map_mul' := by
        intro u v
        apply End.homEquiv.injective
        change kernelRangeDiagramIntertwiner b.asHom b.asHom
          ((v : End F).asHom ≫ (u : End F).asHom) _ =
            kernelRangeDiagramIntertwiner b.asHom b.asHom (v : End F).asHom _ ≫
              kernelRangeDiagramIntertwiner b.asHom b.asHom (u : End F).asHom _
        exact kernelRangeDiagramIntertwiner_comp b.asHom b.asHom b.asHom
          (v : End F).asHom (u : End F).asHom
          (canonicalCentralizerIntertwines b v) (canonicalCentralizerIntertwines b u) }

/-- **The ring representation keeps the original native sequence morphism.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(b\in\operatorname{End}F\) and \(u\in\operatorname{Cent}(\{b\})\),
\(\rho_{\mathrm{KR}}(u).\mathrm{asHom}=\mathrm{KR}(u.\mathrm{asHom})\).
The actual operator is \(b.\mathrm{asHom}\), without a changed model.

Source: derived here.
-/
theorem kernelRangeCentralizerRepresentation_asHom (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) :
    (kernelRangeCentralizerRepresentation b u).asHom =
      kernelRangeDiagramIntertwiner b.asHom b.asHom (u : End F).asHom
        (canonicalCentralizerIntertwines b u) := rfl

/-- **The ring action keeps each original coefficient middle component.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the same \(R,J,F,b,u\) and \(j\in J\), the middle component of
\(\rho_{\mathrm{KR}}(u)_j\) is exactly \(u.\mathrm{asHom}_j\).

Source: derived here.
-/
theorem kernelRangeCentralizerRepresentation_middle (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) (j : J) :
    (((kernelRangeCentralizerRepresentation b u).asHom).app j).τ₂ =
      (u : End F).asHom.app j := rfl

/-- **The canonical kernel/range ring representation is faithful.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(u,v\in\operatorname{Cent}(\{b\})\), equality of their native
kernel/range diagram endomorphisms implies \(u=v\), by the actual middle coefficients.

Source: derived here.
-/
theorem kernelRangeCentralizerRepresentation_injective (b : End F) :
    Function.Injective (kernelRangeCentralizerRepresentation b) := by
  intro u v h
  apply canonicalCentralizerIntertwinerAddMonoidHom_injective b
  apply kernelRangeIntertwinerAddMonoidHom_injective b.asHom b.asHom
  exact congrArg (fun e : End (kernelRangeSequenceDiagram F b.asHom) => e.asHom) h

end MathlibExt.OperatorDiagram
