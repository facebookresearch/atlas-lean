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


public import MathlibExt.Algebra.Homology.ConnesSBI
public import MathlibExt.Algebra.Homology.SBISequence.HomologyWindows
public import MathlibExt.Algebra.Homology.SBISequence.LowDegree

/-!
# Homology subquotients of a Connes SBI presentation

The SBI diagram of a Connes presentation supplies the natural cokernel
identification in degree one and both short exact sequences centred on
homology in degree n + 2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.ConnesSBIPresentation

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {D D' : ConnesSBIPresentation (A := A)}

/-- The first connecting map presents cyclic homology in degree one. -/
abbrev cokernelBZeroIsoHCOne (D : ConnesSBIPresentation (A := A)) :
    cokernel (D.B 0) ≅ D.HC 1 :=
  D.sbiDiagram.cokernelBZeroIsoHCOne D.sbiDiagram_exact D.sbiDiagram_connectiveBoundary

/-- The degree-one cokernel isomorphism recovers the Connes inclusion. -/
@[reassoc (attr := simp)]
theorem cokernelBZeroIsoHCOne_π_hom (D : ConnesSBIPresentation (A := A)) :
    cokernel.π (D.B 0) ≫ D.cokernelBZeroIsoHCOne.hom = D.I 1 :=
  D.sbiDiagram.cokernelBZeroIsoHCOne_π_hom
    D.sbiDiagram_exact D.sbiDiagram_connectiveBoundary

/-- The degree-one cokernel model commutes with the presentation maps. -/
@[reassoc]
theorem Hom.cokernelBZeroIsoHCOne_naturality (F : D ⟶ D') :
    D.cokernelBZeroIsoHCOne.hom ≫ F.hcMap 1 =
      F.toSBIHom.cokernelBZeroMap ≫ D'.cokernelBZeroIsoHCOne.hom :=
  F.toSBIHom.cokernelBZeroIsoHCOne_naturality
    D.sbiDiagram_exact D'.sbiDiagram_exact
    D.sbiDiagram_connectiveBoundary D'.sbiDiagram_connectiveBoundary

/-- The short complex coker(B_(n+1)) → HC_(n+2) → ker(B_n) of a Connes presentation. -/
abbrev cyclicHomologyShortComplex (D : ConnesSBIPresentation (A := A)) (n : ℕ) :
    ShortComplex A :=
  D.sbiDiagram.cyclicHomologyShortComplex D.sbiDiagram_exact n

/-- The short complex coker(S_(n+1)) → H_(n+2) → ker(S_n) of a Connes presentation. -/
abbrev ordinaryHomologyShortComplex (D : ConnesSBIPresentation (A := A)) (n : ℕ) :
    ShortComplex A :=
  D.sbiDiagram.ordinaryHomologyShortComplex D.sbiDiagram_exact n

/-- The Connes short complex centred at cyclic homology is short exact. -/
theorem cyclicHomologyShortComplex_shortExact (D : ConnesSBIPresentation (A := A)) (n : ℕ) :
    (D.cyclicHomologyShortComplex n).ShortExact :=
  D.sbiDiagram.cyclicHomologyShortComplex_shortExact D.sbiDiagram_exact n

/-- The Connes short complex centred at ordinary homology is short exact. -/
theorem ordinaryHomologyShortComplex_shortExact (D : ConnesSBIPresentation (A := A)) (n : ℕ) :
    (D.ordinaryHomologyShortComplex n).ShortExact :=
  D.sbiDiagram.ordinaryHomologyShortComplex_shortExact D.sbiDiagram_exact n

/-- The map of cyclic-homology short complexes induced by a Connes presentation morphism. -/
abbrev Hom.cyclicHomologyShortComplexMap (F : D ⟶ D') (n : ℕ) :
    D.cyclicHomologyShortComplex n ⟶ D'.cyclicHomologyShortComplex n :=
  F.toSBIHom.cyclicHomologyShortComplexMap D.sbiDiagram_exact D'.sbiDiagram_exact n

/-- The map of ordinary-homology short complexes induced by a Connes presentation morphism. -/
abbrev Hom.ordinaryHomologyShortComplexMap (F : D ⟶ D') (n : ℕ) :
    D.ordinaryHomologyShortComplex n ⟶ D'.ordinaryHomologyShortComplex n :=
  F.toSBIHom.ordinaryHomologyShortComplexMap D.sbiDiagram_exact D'.sbiDiagram_exact n

/-- The cyclic short-complex map uses the cyclic homology map on its middle object. -/
@[simp]
theorem Hom.cyclicHomologyShortComplexMap_τ₂ (F : D ⟶ D') (n : ℕ) :
    (F.cyclicHomologyShortComplexMap n).τ₂ = F.hcMap (n + 2) :=
  rfl

/-- The ordinary short-complex map uses the ordinary homology map on its middle object. -/
@[simp]
theorem Hom.ordinaryHomologyShortComplexMap_τ₂ (F : D ⟶ D') (n : ℕ) :
    (F.ordinaryHomologyShortComplexMap n).τ₂ = F.hMap (n + 2) :=
  rfl

end CategoryTheory.ConnesSBIPresentation

end
