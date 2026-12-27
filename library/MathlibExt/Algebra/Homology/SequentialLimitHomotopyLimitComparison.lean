/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.ShortExactHomotopyFiber
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitNaturality

/-!
# The canonical inverse-limit to homotopy-limit map

The native inverse-limit short complex maps its first term to the shifted
cone of the standard product difference. Its first component is the original
limit inclusion into the tower product and its second component is zero.
Epimorphy of the actual difference earns the quasi-isomorphism. The map is
natural for every strict tower map and does not depend on choices of sections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]

/-- The inverse limit maps to the native shifted difference cone. -/
def sequentialLimitToHomotopyLimit (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    limit A ⟶ sequentialHomotopyLimit A :=
  ShortExactHomotopyFiber.comparison (sequentialLimitShortComplex A)

/-- Its first native coordinate is the original limit-to-product inclusion. -/
@[reassoc (attr := simp)]
theorem sequentialLimitToHomotopyLimit_first
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (sequentialLimitToHomotopyLimit A).f n ≫ sequentialHomotopyLimitFirst A n =
      (sequentialLimitToProduct A).f n :=
  ShortExactHomotopyFiber.comparison_first (sequentialLimitShortComplex A) n

/-- The preceding-degree coordinate of the same map is zero. -/
@[reassoc (attr := simp)]
theorem sequentialLimitToHomotopyLimit_second
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (sequentialLimitToHomotopyLimit A).f n ≫ sequentialHomotopyLimitSecond A n = 0 := by
  let p : (sequentialHomotopyLimit A).X n ⟶ (sequentialProduct A).X (n - 1) :=
    (mappingCone.snd (sequentialDifference A)).v (n - 1) (n - 1) (add_zero (n - 1))
  have hp : p = sequentialHomotopyLimitSecond A n := by
    let K : CochainComplex C ℤ := mappingCone (sequentialDifference A)
    let L : CochainComplex C ℤ := sequentialProduct A
    let snd (i : ℤ) : K.X i ⟶ L.X i := homotopyCofiber.sndX (sequentialDifference A) i
    change (CochainComplex.HomComplex.Cochain.ofHoms (F := K) (G := L) snd).v
      (n - 1) (n - 1) (add_zero (n - 1)) = snd (n - 1)
    exact CochainComplex.HomComplex.Cochain.ofHoms_v (F := K) (G := L) snd (n - 1)
  have h : (sequentialLimitToHomotopyLimit A).f n ≫ p = 0 :=
    ShortExactHomotopyFiber.comparison_second (sequentialLimitShortComplex A) n
  exact (congrArg (fun m => (sequentialLimitToHomotopyLimit A).f n ≫ m) hp.symm).trans h

/-- The actual difference-epi hypothesis gives the exact inverse-limit presentation. -/
private theorem limitSequence_shortExact
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (hA : Epi (sequentialDifference A)) :
    (sequentialLimitShortComplex A).ShortExact :=
  ShortComplex.ShortExact.mk' (sequentialLimitShortComplex_exact A) inferInstance hA

/-- The canonical inverse-limit comparison is a quasi-isomorphism when the
actual tower difference is epic. -/
theorem sequentialLimitToHomotopyLimit_quasiIso
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (hA : Epi (sequentialDifference A)) :
    QuasiIso (sequentialLimitToHomotopyLimit A) :=
  ShortExactHomotopyFiber.comparison_quasiIso (sequentialLimitShortComplex A)
    (limitSequence_shortExact A hA)

variable {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B)

/-- A strict tower morphism preserves the native inverse-limit short complex. -/
def sequentialLimitSequenceMap :
    sequentialLimitShortComplex A ⟶ sequentialLimitShortComplex B where
  τ₁ := limMap α
  τ₂ := sequentialProductMap α
  τ₃ := sequentialProductMap α
  comm₁₂ := (sequentialLimitToProduct_naturality α).symm
  comm₂₃ := by
    change sequentialProductMap α ≫ sequentialDifference B =
      sequentialDifference A ≫ sequentialProductMap α
    exact sequentialDifference_naturality α

private theorem fibreMap_eq_holimMap :
    ShortExactHomotopyFiber.map (sequentialLimitSequenceMap α) =
      sequentialHomotopyLimitMap α := by
  let f : sequentialHomotopyLimit A ⟶ sequentialHomotopyLimit B :=
    ShortExactHomotopyFiber.map (sequentialLimitSequenceMap α)
  let g : sequentialHomotopyLimit A ⟶ sequentialHomotopyLimit B :=
    sequentialHomotopyLimitMap α
  let t : sequentialHomotopyLimitCone A ⟶ sequentialHomotopyLimitCone B :=
    sequentialHomotopyLimitConeMap α
  let a : sequentialProduct A ⟶ sequentialProduct B := sequentialProductMap α
  change f = g
  apply HomologicalComplex.hom_ext
  intro n
  have hn : n - 1 + 1 = n := by omega
  have hs : g.f n = t.f (n - 1) := CochainComplex.shiftFunctor_map_f' t (-1 : ℤ) n
  apply (mappingCone.ext_to_iff (sequentialDifference B) (n - 1) n hn _ _).2
  constructor
  · let pA : (sequentialHomotopyLimit A).X n ⟶ (sequentialProduct A).X n :=
      (mappingCone.fst (sequentialDifference A)).1.v (n - 1) n hn
    let pB : (sequentialHomotopyLimit B).X n ⟶ (sequentialProduct B).X n :=
      (mappingCone.fst (sequentialDifference B)).1.v (n - 1) n hn
    have h₁ : f.f n ≫ pB = pA ≫ a.f n :=
      ShortExactHomotopyFiber.map_first (sequentialLimitSequenceMap α) n
    have h₂ : t.f (n - 1) ≫ pB = pA ≫ a.f n :=
      sequentialHomotopyLimitConeMap_first α (n - 1) n hn
    have h₃ : g.f n ≫ pB = t.f (n - 1) ≫ pB := congrArg (fun m => m ≫ pB) hs
    exact h₁.trans (h₃.trans h₂).symm
  · let pA : (sequentialHomotopyLimit A).X n ⟶ (sequentialProduct A).X (n - 1) :=
      (mappingCone.snd (sequentialDifference A)).v (n - 1) (n - 1) (add_zero (n - 1))
    let pB : (sequentialHomotopyLimit B).X n ⟶ (sequentialProduct B).X (n - 1) :=
      (mappingCone.snd (sequentialDifference B)).v (n - 1) (n - 1) (add_zero (n - 1))
    have h₁ : f.f n ≫ pB = pA ≫ a.f (n - 1) :=
      ShortExactHomotopyFiber.map_second (sequentialLimitSequenceMap α) n
    have h₂ : t.f (n - 1) ≫ pB = pA ≫ a.f (n - 1) :=
      sequentialHomotopyLimitConeMap_second α (n - 1)
    have h₃ : g.f n ≫ pB = t.f (n - 1) ≫ pB := congrArg (fun m => m ≫ pB) hs
    exact h₁.trans (h₃.trans h₂).symm

/-- Every actual tower map preserves the canonical limit-to-holim comparison. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_naturality :
    sequentialLimitToHomotopyLimit A ≫ sequentialHomotopyLimitMap α =
      limMap α ≫ sequentialLimitToHomotopyLimit B := by
  rw [← fibreMap_eq_holimMap α]
  exact ShortExactHomotopyFiber.comparison_naturality (sequentialLimitSequenceMap α)

/-- The canonical comparison is a transformation of the actual inverse-limit
and shifted-cone functors. -/
def sequentialLimitToHomotopyLimitNatTrans :
    (lim : (ℕᵒᵖ ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ) ⟶
      sequentialHomotopyLimitFunctor where
  app A := sequentialLimitToHomotopyLimit A
  naturality _ _ α := (sequentialLimitToHomotopyLimit_naturality α).symm

end CochainComplex
