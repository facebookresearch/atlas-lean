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

public import MathlibExt.Algebra.Homology.MixedComplex.Connes
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Products

@[expose] public section

namespace MathlibExtTest.Algebra.Homology.MixedComplex.Connes

open CategoryTheory Limits Opposite
open _root_.MixedComplex
open scoped ZeroObject

noncomputable section

/-- The zero mixed complex used for the Connes bicomplex and its column maps. -/
noncomputable def zeroMixed : MixedComplex (ModuleCat ℤ) where
  underlying := 0
  B := fun _ => 0
  B_sq := by simp
  B_b_zero := by simp
  anticomm := by simp

private theorem zeroMixedObject_isZero (n : ℕ) :
    IsZero (mixedObject zeroMixed n) := by
  change IsZero ((0 : ChainComplex (ModuleCat ℤ) ℕ).X n)
  exact
    (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n).map_isZero
      (isZero_zero _)

private theorem zeroConnesCell_isZero (p q : ℕ) :
    IsZero (((0 : HomologicalComplex₂ (ModuleCat ℤ)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ)).X p).X q) := by
  exact
    (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) q).map_isZero
      ((HomologicalComplex.eval (ChainComplex (ModuleCat ℤ) ℕ)
        (ComplexShape.down ℕ) p).map_isZero (isZero_zero _))

/-- The characterized Connes bicomplex of the zero mixed complex. -/
private noncomputable def zeroConnes : ConnesDoubleData zeroMixed where
  K := 0
  objIso := fun p q _ =>
    (zeroConnesCell_isZero p q).iso (zeroMixedObject_isZero (q - p))
  isZero := fun p q _ => zeroConnesCell_isZero p q
  vertical_spec := by
    intro p q _ _
    exact (zeroConnesCell_isZero p (q + 1)).eq_of_src _ _
  horizontal_spec := by
    intro p q _ _
    exact (zeroConnesCell_isZero (p + 1) q).eq_of_src _ _

example : ChainComplex (ModuleCat ℤ) ℕ :=
  genericMixedConnesTotal zeroConnes

example : ChainComplex (ModuleCat ℤ) ℕ :=
  genericMixedFirstColumn zeroConnes

example : genericMixedFirstColumn zeroConnes ⟶
    genericMixedConnesTotal zeroConnes :=
  genericMixedFirstColumnι zeroConnes

example : (genericMixedConnesShortComplex zeroConnes).ShortExact :=
  genericMixedConnesShortComplex_shortExact zeroConnes

section SuppliedCyclicData

variable (MC : GenericMixedCyclicData zeroMixed)

example (n : ℕ) : (genericMixedChainComplex zeroMixed).homology n ⟶
    GenericMixedCyclicData.HC (A := ModuleCat ℤ) MC n :=
  GenericMixedCyclicData.I (A := ModuleCat ℤ) MC n

example (n : ℕ) :
    GenericMixedCyclicData.HC (A := ModuleCat ℤ) MC (n + 2) ⟶
      GenericMixedCyclicData.HC (A := ModuleCat ℤ) MC n :=
  GenericMixedCyclicData.S (A := ModuleCat ℤ) MC n

example (n : ℕ) : GenericMixedCyclicData.HC (A := ModuleCat ℤ) MC n ⟶
    (genericMixedChainComplex zeroMixed).homology (n + 1) :=
  GenericMixedCyclicData.B (A := ModuleCat ℤ) MC n

example (n : ℕ) :
    GenericMixedCyclicData.S (A := ModuleCat ℤ) MC n ≫
      GenericMixedCyclicData.B (A := ModuleCat ℤ) MC n = 0 :=
  GenericMixedCyclicData.S_comp_B (A := ModuleCat ℤ) MC n

example (n : ℕ) :
    GenericMixedCyclicData.B (A := ModuleCat ℤ) MC n ≫
      GenericMixedCyclicData.I (A := ModuleCat ℤ) MC (n + 1) = 0 :=
  GenericMixedCyclicData.B_comp_I (A := ModuleCat ℤ) MC n

example (n : ℕ) :
    GenericMixedCyclicData.I (A := ModuleCat ℤ) MC (n + 2) ≫
      GenericMixedCyclicData.S (A := ModuleCat ℤ) MC n = 0 :=
  GenericMixedCyclicData.I_comp_S (A := ModuleCat ℤ) MC n

example (n : ℕ) :
    (ShortComplex.mk
      (GenericMixedCyclicData.S (A := ModuleCat ℤ) MC n)
      (GenericMixedCyclicData.B (A := ModuleCat ℤ) MC n)
      (GenericMixedCyclicData.S_comp_B (A := ModuleCat ℤ) MC n)).Exact :=
  GenericMixedCyclicData.exact_SB (A := ModuleCat ℤ) MC n

example (n : ℕ) :
    (ShortComplex.mk
      (GenericMixedCyclicData.B (A := ModuleCat ℤ) MC n)
      (GenericMixedCyclicData.I (A := ModuleCat ℤ) MC (n + 1))
      (GenericMixedCyclicData.B_comp_I (A := ModuleCat ℤ) MC n)).Exact :=
  GenericMixedCyclicData.exact_BI (A := ModuleCat ℤ) MC n

example (n : ℕ) :
    (ShortComplex.mk
      (GenericMixedCyclicData.I (A := ModuleCat ℤ) MC (n + 2))
      (GenericMixedCyclicData.S (A := ModuleCat ℤ) MC n)
      (GenericMixedCyclicData.I_comp_S (A := ModuleCat ℤ) MC n)).Exact :=
  GenericMixedCyclicData.exact_IS (A := ModuleCat ℤ) MC n

end SuppliedCyclicData

private noncomputable def constantIntegerComplex :
    ChainComplex (ModuleCat ℤ) ℤ :=
  ChainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0) (by simp)

example (n : ℤ) :
    (chainTranslateByNegTwo constantIntegerComplex).X n =
      constantIntegerComplex.X (n + 2) := rfl

example (i j : ℤ) :
    (chainTranslateByNegTwo constantIntegerComplex).d i j =
      constantIntegerComplex.d (i + 2) (j + 2) := rfl

example (n : ℤ) :
    (chainTranslateByNegTwoMap (𝟙 constantIntegerComplex)).f n =
      𝟙 (constantIntegerComplex.X (n + 2)) := by
  exact HomologicalComplex.id_f constantIntegerComplex (n + 2)

example (n : ℤ) :
    (chainTranslateByNegTwo constantIntegerComplex).homology n ≅
      constantIntegerComplex.homology (n + 2) :=
  chainTranslateByNegTwoHomologyIso constantIntegerComplex n

private abbrev ZMod : ModuleCat ℤ := ModuleCat.of ℤ ℤ

private noncomputable def constantZ : ℕᵒᵖ ⥤ ModuleCat ℤ :=
  (Functor.const ℕᵒᵖ).obj ZMod

/-- The zero-stage formula includes the first actual transition of the
original inverse sequence; it simplifies to the same projection for a
constant diagram. -/
example :
    (sequentialLimitTailIso constantZ).hom ≫ limit.π constantZ (op 0) =
      limit.π (sequentialTail constantZ) (op 0) := by
  rw [sequentialLimitTailIso_hom_π_zero]
  change limit.π (sequentialTail constantZ) (op 0) ≫ 𝟙 ZMod =
    limit.π (sequentialTail constantZ) (op 0)
  exact Category.comp_id _

/-- Every positive-stage projection is the corresponding tail projection. -/
example (n : ℕ) :
    (sequentialLimitTailIso constantZ).hom ≫ limit.π constantZ (op (n + 1)) =
      limit.π (sequentialTail constantZ) (op n) :=
  sequentialLimitTailIso_hom_π_succ constantZ n

end

end MathlibExtTest.Algebra.Homology.MixedComplex.Connes
