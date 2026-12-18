/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorExactDiagramRepresentationNaturality
public import MathlibExt.Algebra.Homology.OperatorExactDiagramCentralizerUnits

/-!
# Actual inverse-unit squares transport along arbitrary operator intertwiners

The constructed native unit automorphisms carry inverse coefficient
naturality along any actual operator intertwiner. The intertwiner can
be nonmonic; no expected inverse or tensor preservation hypothesis is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM uC vC

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

/-- **Actual automorphism squares give their actual inverse squares.**
Let \(C\) be a category, \(X,Y\) actual objects, and \(a:X\simeq X\), \(b:Y\simeq Y\) actual
automorphisms.

In a category \(C\), let \(a:X\simeq X\), \(b:Y\simeq Y\), and \(p:X\to Y\)
satisfy \(a.\mathrm{hom}\,p=p\,b.\mathrm{hom}\). Then
\(a.\mathrm{inv}\,p=p\,b.\mathrm{inv}\), without assuming \(p\) invertible or monic.

Source: derived here.
-/
theorem automorphismInverse_square {C : Type uC} [Category.{vC} C]
    {X Y : C} (a : X ≅ X) (b : Y ≅ Y) (p : X ⟶ Y)
    (h : a.hom ≫ p = p ≫ b.hom) : a.inv ≫ p = p ≫ b.inv := by
  apply (cancel_mono b.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **Actual centralizer-unit inverses intertwine the native kernel/range diagram map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

Let \(b,c\) be original diagram operators, \(u,v\) actual units of their
canonical centralizers, and \(p:F\to G\) satisfy \(bp=pc\) and \(up=pv\).
The constructed native inverses satisfy
\(\rho_b(u)^{-1}\mathrm{KR}(p)=\mathrm{KR}(p)\rho_c(v)^{-1}\).

Source: derived here.
-/
theorem kernelRangeCentralizerUnit_inverse_naturality (b : End F) (c : End G)
    (u : (Subring.centralizer ({b} : Set (End F)))ˣ)
    (v : (Subring.centralizer ({c} : Set (End G)))ˣ) (p : F ⟶ G)
    (hp : b.asHom ≫ p = p ≫ c.asHom)
    (h : ((u : Subring.centralizer ({b} : Set (End F))) : End F).asHom ≫ p =
      p ≫ ((v : Subring.centralizer ({c} : Set (End G))) : End G).asHom) :
    (kernelRangeCentralizerUnitIso b u).inv ≫
        kernelRangeDiagramIntertwiner b.asHom c.asHom p hp =
      kernelRangeDiagramIntertwiner b.asHom c.asHom p hp ≫
        (kernelRangeCentralizerUnitIso c v).inv := by
  apply automorphismInverse_square
  rw [kernelRangeCentralizerUnitIso_hom, kernelRangeCentralizerUnitIso_hom]
  exact (kernelRangeRepresentation_naturality_iff b c _ _ p hp).mpr h

/-- **Actual unit inverses intertwine the native range/cokernel diagram map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F,G:J\to\mathrm{Mod}_R\).

For the same original \(b,c,u,v,p\), with \(bp=pc\) and \(up=pv\), the actual
quotient-row inverses satisfy
\(\rho_b(u)^{-1}\mathrm{RC}(p)=\mathrm{RC}(p)\rho_c(v)^{-1}\), even for nonmonic \(p\).

Source: derived here.
-/
theorem rangeCokernelCentralizerUnit_inverse_naturality (b : End F) (c : End G)
    (u : (Subring.centralizer ({b} : Set (End F)))ˣ)
    (v : (Subring.centralizer ({c} : Set (End G)))ˣ) (p : F ⟶ G)
    (hp : b.asHom ≫ p = p ≫ c.asHom)
    (h : ((u : Subring.centralizer ({b} : Set (End F))) : End F).asHom ≫ p =
      p ≫ ((v : Subring.centralizer ({c} : Set (End G))) : End G).asHom) :
    (rangeCokernelCentralizerUnitIso b u).inv ≫
        rangeCokernelDiagramIntertwiner b.asHom c.asHom p hp =
      rangeCokernelDiagramIntertwiner b.asHom c.asHom p hp ≫
        (rangeCokernelCentralizerUnitIso c v).inv := by
  apply automorphismInverse_square
  rw [rangeCokernelCentralizerUnitIso_hom, rangeCokernelCentralizerUnitIso_hom]
  exact (rangeCokernelRepresentation_naturality_iff b c _ _ p hp).mpr h

end MathlibExt.OperatorDiagram
