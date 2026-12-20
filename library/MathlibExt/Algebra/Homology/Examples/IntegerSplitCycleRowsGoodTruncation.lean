/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsGoodTruncationUnopNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic

/-!
# A genuinely unbounded integer split row and its native good truncation

Every original term is ℤ³. The differential sends ((a,b),c) to ((c,0),0),
the structural cycles are ℤ², and their homology quotient is the second
coordinate. At zero the actual truncated term is the original cycles
object, with inclusion (a,b) ↦ ((a,b),0); the incoming differential is
((a,b),c) ↦ (c,0). The original negative terms and differential are nonzero.

The existing double-opposite equivalence merely presents this integer row
in the category expected by the opposite-row truncation functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

namespace IntegerSplitCycleRowsGoodTruncation

/-- The original integer boundary and homology coefficient object. -/
abbrev integerObject : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The original structural cycles retain a boundary and a homology coordinate. -/
abbrev cycleObject : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- The original term has two cycle coordinates and one outgoing boundary coordinate. -/
abbrev termObject : ModuleCat ℤ := ModuleCat.of ℤ ((ℤ × ℤ) × ℤ)

/-- The actual first-row boundary inclusion. -/
def boundaryInclusion : integerObject ⟶ cycleObject :=
  ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)

/-- The actual first-row homology quotient. -/
def homologyQuotient : cycleObject ⟶ integerObject :=
  ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

/-- The actual structural cycles inclusion into the original term. -/
def cyclesInclusion : cycleObject ⟶ termObject :=
  ModuleCat.ofHom (LinearMap.inl ℤ (ℤ × ℤ) ℤ)

/-- The actual term projection onto the next boundary coordinate. -/
def boundaryProjection : termObject ⟶ integerObject :=
  ModuleCat.ofHom (LinearMap.snd ℤ (ℤ × ℤ) ℤ)

/-- The original integer differential is the supplied boundary/cycles factorization. -/
def differential : termObject ⟶ termObject :=
  boundaryProjection ≫ boundaryInclusion ≫ cyclesInclusion

/-- The actual differential retains its nonzero integer coordinate formula. -/
lemma differential_apply (a b c : ℤ) : differential ((a, b), c) = ((c, 0), 0) := rfl

/-- The original integer differential is square zero. -/
lemma differential_comp : differential ≫ differential = 0 := by
  ext x
  rcases x with ⟨⟨a, b⟩, c⟩
  rfl

/-- The original integer neighbour permutation, with no boundedness assumption. -/
def downEquiv : ℤ ≃ ℤ where
  toFun i := i - 1
  invFun i := i + 1
  left_inv i := by omega
  right_inv i := by omega

open scoped Classical in
/-- The actual original unbounded integer complex with the nonzero differential in every degree. -/
def integerRow : ChainComplex (ModuleCat ℤ) ℤ where
  X _ := termObject
  d i j := if j + 1 = i then differential else 0
  shape i j hij := by
    change ¬ (j + 1 = i) at hij
    exact if_neg hij
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    change (if j + 1 = i then differential else 0) ≫
      (if k + 1 = j then differential else 0) = 0
    rw [if_pos hij, if_pos hjk, differential_comp]

/-- The first original row has its actual coordinate retraction and section. -/
def firstSplitting :
    (ShortComplex.mk boundaryInclusion homologyQuotient (by ext x; rfl)).Splitting where
  r := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  s := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
  f_r := by ext x; rfl
  s_g := by ext x; rfl
  id := by
    ext x
    rcases x with ⟨a, b⟩
    simp [boundaryInclusion, homologyQuotient, LinearMap.fst, LinearMap.snd,
      LinearMap.inl, LinearMap.inr]

/-- The second original row has its actual cycles retraction and boundary section. -/
def secondSplitting :
    (ShortComplex.mk cyclesInclusion boundaryProjection (by ext x; rfl)).Splitting where
  r := ModuleCat.ofHom (LinearMap.fst ℤ (ℤ × ℤ) ℤ)
  s := ModuleCat.ofHom (LinearMap.inr ℤ (ℤ × ℤ) ℤ)
  f_r := by ext x; rfl
  s_g := by ext x; rfl
  id := by
    ext x
    rcases x with ⟨⟨a, b⟩, c⟩
    simp [cyclesInclusion, boundaryProjection, LinearMap.fst, LinearMap.snd,
      LinearMap.inl, LinearMap.inr]

/-- The original integer row carries the actual two coordinate split rows. -/
def integerSplitRows : SplitCycleRows integerRow downEquiv where
  B _ := integerObject
  Z _ := cycleObject
  H _ := integerObject
  b _ := boundaryInclusion
  p _ := homologyQuotient
  z _ := cyclesInclusion
  d _ := boundaryProjection
  bp _ := by ext x; rfl
  zd _ := by ext x; rfl
  splitting₁ _ := firstSplitting
  splitting₂ _ := secondSplitting
  differential_eq i := by
    change (if i - 1 + 1 = i then differential else 0) = _
    rw [if_pos (by omega)]
    rfl
  rel_iff i j := by
    change j + 1 = i ↔ i - 1 = j
    omega

/-- The existing native double-opposite functor preserves addition. -/
private instance doubleOpposite_additive : (opOp (ModuleCat ℤ)).Additive where
  map_add {X Y} f g := rfl

/-- The actual integer row in the double-opposite category expected by row truncation. -/
abbrev oppositeIntegerRow : ChainComplex (ModuleCat ℤ)ᵒᵖᵒᵖ ℤ :=
  ((opOp (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).obj integerRow

/-- The actual integer split rows transported through the existing double-opposite functor. -/
def oppositeIntegerSplitRows : SplitCycleRows oppositeIntegerRow downEquiv :=
  integerSplitRows.map (opOp (ModuleCat ℤ))

/-- The native good-truncated row at zero, retaining its original integer source data. -/
abbrev truncatedRow : ChainComplex (ModuleCat ℤ)ᵒᵖᵒᵖ ℤ :=
  rowGoodTruncGE oppositeIntegerRow 0

/-- At zero the actual native truncated term identifies with the original ℤ² cycles object. -/
def truncatedAtIso : truncatedRow.X 0 ≅ Opposite.op (Opposite.op cycleObject) :=
  oppositeIntegerSplitRows.goodTruncAtIso 0

/-- At one the actual native truncated term identifies with the original ℤ³ term. -/
def truncatedOneIso : truncatedRow.X 1 ≅ Opposite.op (Opposite.op termObject) :=
  rowGoodTruncGEAboveIso oppositeIntegerRow 0 1 (by decide)

/-- The actual endpoint inclusion retains the original integer cycles inclusion. -/
lemma truncatedAtIso_inclusion :
    truncatedAtIso.hom ≫ cyclesInclusion.op.op =
      (rowGoodTruncGEι oppositeIntegerRow 0).f 0 :=
  oppositeIntegerSplitRows.goodTruncAtIso_hom_z 0

/-- The actual first incoming differential is the integer boundary-to-cycles map. -/
lemma truncated_incoming_chart :
    truncatedRow.d 1 0 ≫ truncatedAtIso.hom =
      truncatedOneIso.hom ≫ boundaryProjection.op.op ≫ boundaryInclusion.op.op := by
  letI : Mono cyclesInclusion := secondSplitting.mono_f
  letI : Mono cyclesInclusion.op.op := by infer_instance
  apply (cancel_mono cyclesInclusion.op.op).1
  rw [Category.assoc, truncatedAtIso_inclusion, rowGoodTruncGE_d_ι]
  change (rowGoodTruncGEι oppositeIntegerRow 0).f 1 ≫ differential.op.op = _
  rw [← rowGoodTruncGEAboveIso_hom oppositeIntegerRow 0 1 (by decide)]
  rfl

/-- The charted actual incoming map sends ((a,b),c) to (c,0). -/
lemma truncated_incoming_apply (a b c : ℤ) :
    (truncatedOneIso.inv ≫ truncatedRow.d 1 0 ≫ truncatedAtIso.hom).unop.unop
        ((a, b), c) = (c, 0) := by
  have h : truncatedOneIso.inv ≫ truncatedRow.d 1 0 ≫ truncatedAtIso.hom =
      boundaryProjection.op.op ≫ boundaryInclusion.op.op := by
    rw [Category.assoc, truncated_incoming_chart, truncatedOneIso.inv_hom_id_assoc]
  rw [h]
  rfl

/-- The actual lower endpoint differential vanishes because its target native term is zero. -/
lemma truncated_outgoing_zero : truncatedRow.d 0 (-1) = 0 :=
  rowGoodTruncGE_d_at oppositeIntegerRow 0 (-1) (by decide)

/-- The new second splitting at zero has the canonical zero boundary section. -/
lemma truncated_second_section_zero :
    ((oppositeIntegerSplitRows.goodTruncGE 0).splitting₂ 0).s = 0 := by
  rw [oppositeIntegerSplitRows.goodTruncGE_splitting₂_at,
    oppositeIntegerSplitRows.goodTruncSecondSplittingAt_s]

/-- The first original homology quotient and its original splitting are retained at zero. -/
lemma truncated_first_splitting :
    (oppositeIntegerSplitRows.goodTruncGE 0).splitting₁ 0 =
      (oppositeIntegerSplitRows.splitting₁ 0).ofIso
        (oppositeIntegerSplitRows.goodTruncFirstRowIso 0 0 (le_refl 0)) :=
  oppositeIntegerSplitRows.goodTruncGE_splitting₁_at 0

/-- The computed actual endpoint homology projection is the original second cycle coordinate. -/
lemma truncated_endpoint_projection :
    (oppositeIntegerSplitRows.goodTruncGE 0).endpointHomologyProjection 0 ≫
        oppositeIntegerSplitRows.goodTruncHomologyInclusion 0 0 =
      truncatedAtIso.hom ≫ homologyQuotient.op.op :=
  oppositeIntegerSplitRows.goodTrunc_endpointHomologyProjection 0

/-- The actual charted endpoint homology projection sends (a,b) to b. -/
lemma truncated_endpoint_projection_apply (a b : ℤ) :
    (truncatedAtIso.inv ≫
        (oppositeIntegerSplitRows.goodTruncGE 0).endpointHomologyProjection 0 ≫
          oppositeIntegerSplitRows.goodTruncHomologyInclusion 0 0).unop.unop (a, b) = b := by
  have h : truncatedAtIso.inv ≫
      (oppositeIntegerSplitRows.goodTruncGE 0).endpointHomologyProjection 0 ≫
        oppositeIntegerSplitRows.goodTruncHomologyInclusion 0 0 = homologyQuotient.op.op := by
    rw [Category.assoc, truncated_endpoint_projection, truncatedAtIso.inv_hom_id_assoc]
  rw [h]
  rfl

/-- The actual integer endpoint chart has the canonical lowest-degree normalization. -/
lemma truncated_lowest_chart :
    oppositeIntegerSplitRows.goodTruncUnopMapHomologyIso (𝟭 (ModuleCat ℤ)ᵒᵖ)
        0 0 (le_refl 0) =
      (𝟭 (ModuleCat ℤ)ᵒᵖ).lowestDegreeHomologyIso truncatedRow.unop 0 ≪≫
        (𝟭 (ModuleCat ℤ)ᵒᵖ).mapIso
          (oppositeIntegerSplitRows.goodTruncUnopOriginalHomologyIso 0) :=
  oppositeIntegerSplitRows.goodTruncUnopMapHomologyIso_at (𝟭 (ModuleCat ℤ)ᵒᵖ) 0

/-- The original negative term remains nonzero, so no strict original-row bound is available. -/
lemma original_negative_term_nonzero : ¬ IsZero (oppositeIntegerRow.X (-1)) := by
  intro h
  have hx : IsZero termObject := h.unop.unop
  have he : (𝟙 termObject : termObject ⟶ termObject) ((0, 0), 1) =
      (0 : termObject ⟶ termObject) ((0, 0), 1) :=
    congrArg (fun f : termObject ⟶ termObject => f ((0, 0), 1)) (hx.eq_of_src _ _)
  norm_num at he

/-- The original unop row is not strictly bounded from zero. -/
lemma original_unop_not_strictlyGE : ¬ oppositeIntegerRow.unop.IsStrictlyGE 0 := by
  intro h
  letI := h
  exact original_negative_term_nonzero
    (oppositeIntegerRow.unop.isZero_of_isStrictlyGE 0 (-1) (by decide)).op

/-- The original integer differential at the last negative target is genuinely nonzero. -/
lemma original_differential_nonzero : integerRow.d 0 (-1) ≠ 0 := by
  intro h
  have he := congrArg (fun f : termObject ⟶ termObject => f ((0, 0), 1)) h
  norm_num [integerRow, differential_apply] at he

end IntegerSplitCycleRowsGoodTruncation
