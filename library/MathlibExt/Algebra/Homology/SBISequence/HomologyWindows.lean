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


public import MathlibExt.Algebra.Homology.SBISequence
public import MathlibExt.Algebra.Homology.ShortComplex.ExactSequence

/-!
# Short exact sequences in an SBI diagram

The five terms around cyclic homology give a short exact sequence from
the cokernel of the preceding connecting map to cyclic homology and then
to the kernel of the following connecting map. The five terms around
ordinary homology give the corresponding short exact sequence with
cokernel and kernel of periodicity maps. Both constructions use the
given SBI maps and commute with morphisms of diagrams.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.NatSBIDiagram

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {D D' D'' : NatSBIDiagram (A := A)}

/-- The five terms of SBI centred at cyclic homology in degree n + 2. -/
abbrev cyclicHomologyWindow (D : NatSBIDiagram (A := A)) (n : ℕ) :
    ComposableArrows A 4 :=
  mk₄ (D.B (n + 1)) (D.I (n + 2)) (D.S n) (D.B n)

/-- The five terms of SBI centred at ordinary homology in degree n + 2. -/
abbrev ordinaryHomologyWindow (D : NatSBIDiagram (A := A)) (n : ℕ) :
    ComposableArrows A 4 :=
  mk₄ (D.S (n + 1)) (D.B (n + 1)) (D.I (n + 2)) (D.S n)

/-- The cyclic-homology window inherits exactness from SBI. -/
theorem cyclicHomologyWindow_exact (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) : (D.cyclicHomologyWindow n).Exact :=
  exact_of_δ₀ (hD.exact_BI (n + 1)).exact_toComposableArrows
    (exact_of_δ₀ (hD.exact_IS n).exact_toComposableArrows
      (hD.exact_SB n).exact_toComposableArrows)

/-- The ordinary-homology window inherits exactness from SBI. -/
theorem ordinaryHomologyWindow_exact (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) : (D.ordinaryHomologyWindow n).Exact :=
  exact_of_δ₀ (hD.exact_SB (n + 1)).exact_toComposableArrows
    (exact_of_δ₀ (hD.exact_BI (n + 1)).exact_toComposableArrows
      (hD.exact_IS n).exact_toComposableArrows)

/-- The component maps of an SBI morphism restrict to the cyclic-homology window. -/
abbrev Hom.cyclicHomologyWindowMap (F : D ⟶ D') (n : ℕ) :
    D.cyclicHomologyWindow n ⟶ D'.cyclicHomologyWindow n :=
  homMk₄ (F.hcMap (n + 1)) (F.hMap (n + 2)) (F.hcMap (n + 2))
    (F.hcMap n) (F.hMap (n + 1))
    (F.B_naturality (n + 1)) (F.I_naturality (n + 2))
    (F.S_naturality n) (F.B_naturality n)

/-- The component maps of an SBI morphism restrict to the ordinary-homology window. -/
abbrev Hom.ordinaryHomologyWindowMap (F : D ⟶ D') (n : ℕ) :
    D.ordinaryHomologyWindow n ⟶ D'.ordinaryHomologyWindow n :=
  homMk₄ (F.hcMap (n + 3)) (F.hcMap (n + 1)) (F.hMap (n + 2))
    (F.hcMap (n + 2)) (F.hcMap n)
    (F.S_naturality (n + 1)) (F.B_naturality (n + 1))
    (F.I_naturality (n + 2)) (F.S_naturality n)

/-- The short complex coker(B_(n+1)) → HC_(n+2) → ker(B_n). -/
abbrev cyclicHomologyShortComplex (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) : ShortComplex A :=
  middleKernelCokernelSequence (D.cyclicHomologyWindow n)
    (D.cyclicHomologyWindow_exact hD n).toIsComplex

/-- The short complex coker(S_(n+1)) → H_(n+2) → ker(S_n). -/
abbrev ordinaryHomologyShortComplex (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) : ShortComplex A :=
  middleKernelCokernelSequence (D.ordinaryHomologyWindow n)
    (D.ordinaryHomologyWindow_exact hD n).toIsComplex

/-- The short complex centred at cyclic homology is short exact. -/
theorem cyclicHomologyShortComplex_shortExact (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) : (D.cyclicHomologyShortComplex hD n).ShortExact :=
  middleKernelCokernelSequence_shortExact _ (D.cyclicHomologyWindow_exact hD n)

/-- The short complex centred at ordinary homology is short exact. -/
theorem ordinaryHomologyShortComplex_shortExact (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) : (D.ordinaryHomologyShortComplex hD n).ShortExact :=
  middleKernelCokernelSequence_shortExact _ (D.ordinaryHomologyWindow_exact hD n)

/-- The first arrow of the cyclic-homology short complex descends the inclusion. -/
@[reassoc (attr := simp)]
theorem cyclicHomologyShortComplex_π_f (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) :
    cokernel.π (D.B (n + 1)) ≫ (D.cyclicHomologyShortComplex hD n).f = D.I (n + 2) := by
  let W : ComposableArrows A 4 := D.cyclicHomologyWindow n
  let hW : W.IsComplex := (D.cyclicHomologyWindow_exact hD n).toIsComplex
  have h := middleKernelCokernelSequence_π_f W hW
  change (cokernel.π (D.B (n + 1)) : D.H (n + 2) ⟶ cokernel (D.B (n + 1))) ≫
    (D.cyclicHomologyShortComplex hD n).f = D.I (n + 2) at h
  exact h

/-- The last arrow of the cyclic-homology short complex lifts periodicity. -/
@[reassoc (attr := simp)]
theorem cyclicHomologyShortComplex_g_ι (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) :
    (D.cyclicHomologyShortComplex hD n).g ≫ kernel.ι (D.B n) = D.S n :=
  middleKernelCokernelSequence_g_ι _ _

/-- The first arrow of the ordinary-homology short complex descends the connecting map. -/
@[reassoc (attr := simp)]
theorem ordinaryHomologyShortComplex_π_f (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) :
    cokernel.π (D.S (n + 1)) ≫ (D.ordinaryHomologyShortComplex hD n).f = D.B (n + 1) := by
  let W : ComposableArrows A 4 := D.ordinaryHomologyWindow n
  let hW : W.IsComplex := (D.ordinaryHomologyWindow_exact hD n).toIsComplex
  have h := middleKernelCokernelSequence_π_f W hW
  change (cokernel.π (D.S (n + 1)) : D.HC (n + 1) ⟶ cokernel (D.S (n + 1))) ≫
    (D.ordinaryHomologyShortComplex hD n).f = D.B (n + 1) at h
  exact h

/-- The last arrow of the ordinary-homology short complex lifts the inclusion. -/
@[reassoc (attr := simp)]
theorem ordinaryHomologyShortComplex_g_ι (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (n : ℕ) :
    (D.ordinaryHomologyShortComplex hD n).g ≫ kernel.ι (D.S n) = D.I (n + 2) :=
  middleKernelCokernelSequence_g_ι _ _

/-- An SBI morphism induces the map of the short complexes centred at cyclic homology. -/
def Hom.cyclicHomologyShortComplexMap (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    D.cyclicHomologyShortComplex hD n ⟶ D'.cyclicHomologyShortComplex hD' n :=
  middleKernelCokernelSequenceMap (F.cyclicHomologyWindowMap n)
    (D.cyclicHomologyWindow_exact hD n).toIsComplex
    (D'.cyclicHomologyWindow_exact hD' n).toIsComplex

/-- An SBI morphism induces the map of the short complexes centred at ordinary homology. -/
def Hom.ordinaryHomologyShortComplexMap (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    D.ordinaryHomologyShortComplex hD n ⟶ D'.ordinaryHomologyShortComplex hD' n :=
  middleKernelCokernelSequenceMap (F.ordinaryHomologyWindowMap n)
    (D.ordinaryHomologyWindow_exact hD n).toIsComplex
    (D'.ordinaryHomologyWindow_exact hD' n).toIsComplex

/-- The cyclic middle component of the short-complex map is the original cyclic homology map. -/
@[simp]
theorem Hom.cyclicHomologyShortComplexMap_τ₂ (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    (F.cyclicHomologyShortComplexMap hD hD' n).τ₂ = F.hcMap (n + 2) :=
  rfl

/-- The ordinary middle component of the short-complex map is the original homology map. -/
@[simp]
theorem Hom.ordinaryHomologyShortComplexMap_τ₂ (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    (F.ordinaryHomologyShortComplexMap hD hD' n).τ₂ = F.hMap (n + 2) :=
  rfl

/-- The left component of the cyclic window map descends the ordinary homology map. -/
@[reassoc]
theorem Hom.cyclicHomologyShortComplexMap_π (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    cokernel.π (D.B (n + 1)) ≫ (F.cyclicHomologyShortComplexMap hD hD' n).τ₁ =
      F.hMap (n + 2) ≫ cokernel.π (D'.B (n + 1)) := by
  let W : ComposableArrows A 4 := D.cyclicHomologyWindow n
  let W' : ComposableArrows A 4 := D'.cyclicHomologyWindow n
  let hW : W.IsComplex := (D.cyclicHomologyWindow_exact hD n).toIsComplex
  let hW' : W'.IsComplex := (D'.cyclicHomologyWindow_exact hD' n).toIsComplex
  let φ : W ⟶ W' := F.cyclicHomologyWindowMap n
  have h := middleKernelCokernelSequenceMap_π (S := W) (T := W') φ hW hW'
  change (cokernel.π (D.B (n + 1)) : D.H (n + 2) ⟶ cokernel (D.B (n + 1))) ≫
      (F.cyclicHomologyShortComplexMap hD hD' n).τ₁ = F.hMap (n + 2) ≫
        (cokernel.π (D'.B (n + 1)) : D'.H (n + 2) ⟶ cokernel (D'.B (n + 1))) at h
  exact h

/-- The right component of the cyclic window map lifts the cyclic homology map. -/
@[reassoc]
theorem Hom.cyclicHomologyShortComplexMap_ι (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    (F.cyclicHomologyShortComplexMap hD hD' n).τ₃ ≫ kernel.ι (D'.B n) =
      kernel.ι (D.B n) ≫ F.hcMap n :=
  middleKernelCokernelSequenceMap_ι _ _ _

/-- The left component of the ordinary window map descends the cyclic homology map. -/
@[reassoc]
theorem Hom.ordinaryHomologyShortComplexMap_π (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    cokernel.π (D.S (n + 1)) ≫ (F.ordinaryHomologyShortComplexMap hD hD' n).τ₁ =
      F.hcMap (n + 1) ≫ cokernel.π (D'.S (n + 1)) := by
  let W : ComposableArrows A 4 := D.ordinaryHomologyWindow n
  let W' : ComposableArrows A 4 := D'.ordinaryHomologyWindow n
  let hW : W.IsComplex := (D.ordinaryHomologyWindow_exact hD n).toIsComplex
  let hW' : W'.IsComplex := (D'.ordinaryHomologyWindow_exact hD' n).toIsComplex
  let φ : W ⟶ W' := F.ordinaryHomologyWindowMap n
  have h := middleKernelCokernelSequenceMap_π (S := W) (T := W') φ hW hW'
  change (cokernel.π (D.S (n + 1)) : D.HC (n + 1) ⟶ cokernel (D.S (n + 1))) ≫
      (F.ordinaryHomologyShortComplexMap hD hD' n).τ₁ = F.hcMap (n + 1) ≫
        (cokernel.π (D'.S (n + 1)) : D'.HC (n + 1) ⟶ cokernel (D'.S (n + 1))) at h
  exact h

/-- The right component of the ordinary window map lifts the cyclic homology map. -/
@[reassoc]
theorem Hom.ordinaryHomologyShortComplexMap_ι (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact) (n : ℕ) :
    (F.ordinaryHomologyShortComplexMap hD hD' n).τ₃ ≫ kernel.ι (D'.S n) =
      kernel.ι (D.S n) ≫ F.hcMap (n + 2) :=
  middleKernelCokernelSequenceMap_ι _ _ _

end CategoryTheory.NatSBIDiagram

end
