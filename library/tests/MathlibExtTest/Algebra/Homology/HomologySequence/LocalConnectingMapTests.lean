/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ThreeComponentHomologyIso
public import MathlibExt.Algebra.Homology.HomologySequence.DegreewiseSplitting
public import MathlibExt.Algebra.Homology.HomologySequence.RowTransition
public import Mathlib.Algebra.Homology.Additive

/-! Local homology and connecting maps in actual split rows. -/

-- The examples and their fixtures are local to this test module.
set_option linter.privateModule false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex.ShortExact HomologicalComplex

namespace HomologicalComplex.LocalConnectingMapTest

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type*} {c : ComplexShape ι}

private def splitPair (K L : HomologicalComplex C c) : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (biprod.inl : K ⟶ K ⊞ L) (biprod.snd : K ⊞ L ⟶ L) (by simp)

private theorem splitPairExact (K L : HomologicalComplex C c) : (splitPair K L).ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct K L).shortExact

private def splitAt (K L : HomologicalComplex C c) (n : ι) :
    ((splitPair K L).map (HomologicalComplex.eval C c n)).Splitting :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct K L).map (HomologicalComplex.eval C c n)

private theorem isoFirstComponent (K L : HomologicalComplex C c) (n : ι)
    (h : IsZero (L.X n)) : IsIso ((splitPair K L).f.f n) := by
  let S := (splitPair K L).map (HomologicalComplex.eval C c n)
  have hS : S.ShortExact := (splitAt K L n).shortExact
  have hZero : IsZero S.X₃ := h
  change IsIso S.f
  exact hS.isIso_f_iff.mpr hZero

example (K L : HomologicalComplex C c) (i : ι)
    (hPrev : IsZero (L.X (c.prev i))) (hMid : IsZero (L.X i))
    (hNext : IsZero (L.X (c.next i))) :
    IsIso (homologyMap (splitPair K L).f i) :=
  @homologyMap_isIso_of_three_component_isos C _ _ ι c K (K ⊞ L) (splitPair K L).f i
    (isoFirstComponent K L (c.prev i) hPrev) (isoFirstComponent K L i hMid)
    (isoFirstComponent K L (c.next i) hNext)

example (K L : HomologicalComplex C c) {T : C} (i j : ι) (hij : c.Rel i j)
    (x₃ : T ⟶ L.X i) (hx₃ : x₃ ≫ L.d i j = 0) :
    L.liftCycles (i := i) x₃ j (c.next_eq' hij) hx₃ ≫
      L.homologyπ i ≫ (splitPairExact K L).δ i j hij = 0 := by
  let S := splitPair K L
  let u : L ⟶ K ⊞ L := biprod.inr
  let x₂ : T ⟶ S.X₂.X i := x₃ ≫ u.f i
  have hSection : u ≫ S.g = 𝟙 L := by
    change (biprod.inr : L ⟶ K ⊞ L) ≫ biprod.snd = 𝟙 L
    exact biprod.inr_snd
  have hSectionAt : u.f i ≫ S.g.f i = 𝟙 (L.X i) :=
    congrArg (fun f => f.f i) hSection
  have hx₂ : x₂ ≫ S.g.f i = x₃ :=
    (Category.assoc x₃ (u.f i) (S.g.f i)).trans
      ((congrArg (fun f => x₃ ≫ f) hSectionAt).trans (Category.comp_id x₃))
  have hDiff : x₂ ≫ S.X₂.d i j = 0 := by
    change (x₃ ≫ u.f i) ≫ (K ⊞ L).d i j = 0
    rw [Category.assoc, u.comm i j, ← Category.assoc, hx₃, Limits.zero_comp]
  let σ (n : ι) := splitAt K L n
  have hLift : degreewiseBoundaryLift σ i j x₂ = 0 := by
    change x₂ ≫ S.X₂.d i j ≫ (σ j).r = 0
    rw [← Category.assoc, hDiff, Limits.zero_comp]
  have hCycle : degreewiseBoundaryCycle σ i j x₃ hx₃ x₂ hx₂ = 0 := by
    apply (cancel_mono (S.X₁.iCycles j)).1
    rw [Limits.zero_comp]
    exact (degreewiseBoundaryCycle_iCycles σ i j x₃ hx₃ x₂ hx₂).trans hLift
  have hBoundary := δ_eq_degreewiseBoundaryLift σ (splitPairExact K L) i j hij x₃ hx₃ x₂ hx₂
  exact hBoundary.trans
    ((congrArg (fun v => v ≫ S.X₁.homologyπ j) hCycle).trans Limits.zero_comp)

example {K₀ K₁ K₂ R₀ R₁ : HomologicalComplex C c}
    {a : K₀ ⟶ K₁} {b : K₁ ⟶ R₀} {a' : K₁ ⟶ K₂} {b' : K₂ ⟶ R₁}
    (w₀ : a ≫ b = 0) (w₁ : a' ≫ b' = 0)
    (h₀ : (ShortComplex.mk a b w₀).ShortExact) (h₁ : (ShortComplex.mk a' b' w₁).ShortExact)
    (i j : ι) (hij : c.Rel i j) (hPrev : homologyMap a j = 0)
    {Z : C} (e : R₀.homology j ≅ R₁.homology i ⊞ Z)
    (hδ : h₁.δ i j hij ≫ homologyMap b j =
      (biprod.inl : R₁.homology i ⟶ R₁.homology i ⊞ Z) ≫ e.inv)
    (hp : homologyMap b j ≫ e.hom ≫ (biprod.snd : R₁.homology i ⊞ Z ⟶ Z) = 0) :
    homologyMap a' j = 0 := by
  let vNext : R₁.homology i ⟶ R₀.homology j := biprod.inl ≫ e.inv
  let v : R₀.homology j ⟶ Z := e.hom ≫ biprod.snd
  have wv : vNext ≫ v = 0 := by
    simp only [vNext, v, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd]
  let Q : ShortComplex C :=
    ShortComplex.mk (biprod.inl : R₁.homology i ⟶ R₁.homology i ⊞ Z)
      (biprod.snd : R₁.homology i ⊞ Z ⟶ Z) (by simp)
  let eQ : Q ≅ ShortComplex.mk vNext v wv :=
    ShortComplex.isoMk (Iso.refl _) e.symm (Iso.refl _)
      (by exact Category.id_comp vNext)
      (by
        change e.inv ≫ e.hom ≫ Q.g = Q.g ≫ 𝟙 Z
        exact (Iso.inv_hom_id_assoc e Q.g).trans (Category.comp_id Q.g).symm)
  have hQ : Q.Exact := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact.exact
  have hRow : (ShortComplex.mk vNext v wv).Exact := ShortComplex.exact_of_iso eQ hQ
  exact homology_transition_eq_zero_of_exact_row
    w₀ w₁ h₀ h₁ i j hij hPrev vNext v wv hRow hδ hp

end HomologicalComplex.LocalConnectingMapTest
