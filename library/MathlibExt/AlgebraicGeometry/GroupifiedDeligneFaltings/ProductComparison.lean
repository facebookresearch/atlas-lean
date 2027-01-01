/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ProductSections
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Comparison

/-!
# Tensor compatibility of denominator-clearing comparisons

In a Deligne–Faltings chart over a commutative monoid, tensoring normalized comparisons between
two pairs of fraction realizations gives the normalized comparison between their products.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories Scheme.Modules
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {D : DeligneFaltingsChart X P} {U : X.Opens}
variable {v v' w w' : Groupification P}

private def prodDenProbe {r s : Rep v} {a b : Rep w} (i : r ⟶ s) (j : a ⟶ b) :=
  ((factorProbe (D := D) i.den).pair (factorProbe j.den)).post (D.multiplication s.den b.den)

private lemma prodDen_readout {r s : Rep v} {a b : Rep w} (i : r ⟶ s) (j : a ⟶ b)
    (d : Γ(D.module r.den, U)) (z : Γ(D.module i.factor, U))
    (e : Γ(D.module a.den, U)) (t : Γ(D.module j.factor, U)) :
    (prodDenProbe (D := D) i j).readout (U := U) ((d, z), (e, t)) = mulElem D (push i.den d z)
      (push j.den e t) := by
  unfold prodDenProbe
  erw [Probes.post_readout, Probes.pair_readout, factor_read, factor_read]; rfl

private lemma clear_prod_along {r s : Rep v} {a b : Rep w} (H : Realization D r)
    (K : Realization D a) (i : r ⟶ s) (j : a ⟶ b) :
    ((H.prod D K).along (prodArrow i j)).clear.hom = ((H.along i).prod D (K.along j)).clear.hom :=
      by
  let lines := (Probes.leaf H.line).pair (Probes.leaf K.line)
  let den := prodDenProbe (D := D) i j
  apply (lines.pair den).detect
  rintro U ⟨⟨x, y⟩, ⟨⟨d, z⟩, ⟨e, t⟩⟩⟩
  have h : (lines.pair den).readout (U := U) ((x, y), ((d, z), (e, t))) =
      localTensor _ _ _ (localTensor _ _ _ x y) (mulElem D (push i.den d z) (push j.den e t)) := by
    dsimp only [lines, den]
    erw [Probes.pair_readout, Probes.pair_readout, Probes.leaf_readout, Probes.leaf_readout,
      prodDen_readout]
  erw [h]
  exact (H.act_prod_along K i j x y d z e t).trans
    ((H.along i).act_prod (K.along j) x y (push i.den d z) (push j.den e t)).symm

/-- Simultaneous refinements preserve the product realization via its identity map. -/
lemma Tracks.along_prod {r s : Rep v} {a b : Rep w} (H : Realization D r) (K : Realization D a)
    (i : r ⟶ s) (j : a ⟶ b) : Tracks (H.prod D K) ((H.along i).prod D (K.along j)) (𝟙 _) := by
  apply Tracks.of_along_clear (H.prod D K) ((H.along i).prod D (K.along j)) (prodArrow i j)
  change tensorMap (𝟙 (moduleTensor X H.line K.line)) (𝟙 (D.module (s.den * b.den))) ≫ _ = _
  rw [tensorMap_id]
  exact (Category.id_comp _).trans (clear_prod_along H K i j).symm

/-- An equality of clearing morphisms gives equality on pure local sections. -/
lemma act_of_clear {r : Rep w} {H K : Realization D r} {f : H.line ⟶ K.line}
    (h : tensorMap f (𝟙 (D.module r.den)) ≫ K.clear.hom = H.clear.hom) (x : Γ(H.line, U))
      (d : Γ(D.module r.den, U)) :
    K.act (f.app U x) d = H.act x d := by
  have eq := congrArg (fun m : moduleTensor X H.line (D.module r.den) ⟶ D.module r.num ↦ m.app U
    (localTensor _ _ _ x d)) h
  exact (congrArg (K.clear.hom.app U) (tensorMap_elem f (𝟙 _) x d)).symm.trans eq

private lemma tensor_same {r : Rep v} {s : Rep w} {H H' : Realization D r} {K K' : Realization D s}
    (f : H.line ⟶ H'.line) (g : K.line ⟶ K'.line)
    (hf : tensorMap f (𝟙 (D.module r.den)) ≫ H'.clear.hom = H.clear.hom)
    (hg : tensorMap g (𝟙 (D.module s.den)) ≫ K'.clear.hom = K.clear.hom) :
    Tracks (H.prod D K) (H'.prod D K') (tensorMap f g) := by
  apply Tracks.of_equal_rep
  let line := (Probes.leaf H.line).pair (Probes.leaf K.line)
  let den := factorProbe (D := D) (rfl : r.den * s.den = _)
  apply (line.pair den).detect
  rintro U ⟨⟨x, y⟩, ⟨d, e⟩⟩
  have eq : (line.pair den).readout (U := U) ((x, y), (d, e)) = localTensor _ _ _ (localTensor _ _
    _ x y)
    (mulElem D d e) := by
    dsimp only [line, den]
    erw [Probes.pair_readout, Probes.pair_readout, Probes.leaf_readout, Probes.leaf_readout,
      factor_read]; rfl
  have h₁ := tensorMap_elem (tensorMap f g) (𝟙 (D.module (r.den * s.den))) (localTensor _ _ _ x y)
    (mulElem D d e)
  have h₂ := (congrArg (fun t ↦ localTensor _ _ _ t (mulElem D d e)) (tensorMap_elem f g x y))
  erw [eq, Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg ((H'.prod D K').clear.hom.app U) (h₁.trans h₂)).trans ?_
  exact (H'.act_prod K' (f.app U x) (g.app U y) d e).trans
    ((congrArg₂ (mulElem D) (act_of_clear hf x d) (act_of_clear hg y e)).trans (H.act_prod K x y d
      e).symm)

/-- Tensoring two normalized comparisons gives the normalized comparison of products. -/
lemma Tracks.tensor {r : Rep v} {s : Rep w} {r' : Rep v'} {s' : Rep w'}
    {H : Realization D r} {K : Realization D s} {H' : Realization D r'} {K' : Realization D s'}
    {f : H.line ⟶ H'.line} {g : K.line ⟶ K'.line} (hf : Tracks H H' f) (hg : Tracks K K' g) :
    Tracks (H.prod D K) (H'.prod D K') (tensorMap f g) := by
  have h₁ := hf.choose
  have h₂ := hg.choose
  cases h₁; cases h₂
  let i := IsFiltered.leftToMax r r'
  let j := IsFiltered.rightToMax r r'
  let i' := IsFiltered.leftToMax s s'
  let j' := IsFiltered.rightToMax s s'
  have mid := tensor_same (H := H.along i) (H' := H'.along j) (K := K.along i') (K' := K'.along j')
    f g (hf.clear i j) (hg.clear i' j')
  have pre := Tracks.along_prod H K i i'
  have post : Tracks ((H'.along j).prod D (K'.along j')) (H'.prod D K') (𝟙 _) :=
    Tracks.inv (H := H'.prod D K') (K := (H'.along j).prod D (K'.along j'))
      (e := Iso.refl _) (Tracks.along_prod H' K' j j')
  have chain := (pre.trans mid).trans post
  have hEq : ((𝟙 (moduleTensor X H.line K.line)) ≫ tensorMap f g) ≫ (𝟙 (moduleTensor X H'.line
    K'.line)) =
      tensorMap f g := (Category.comp_id _).trans (Category.id_comp _)
  exact (congrArg (Tracks (H.prod D K) (H'.prod D K')) hEq).mp chain

end FractionDescent
end
