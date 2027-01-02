/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFAlignedBases

/-!
# Products of framed presentations

The chart multiplication gives a frame on the product label. Restricting both inputs
on a source neighborhood leaves the resulting target frame unchanged.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
  {a b c : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left} {q : Z ⟶ V.left}
  {P Q : Neighborhood ((p ≫ V.hom) ≫ f)}

open TestSection CoherentCurveLinearSeries GeometricHiggsFamilies
open AlgebraicLineBundleFamilies LineBundleTaskContracts NativeTensorComparisons

variable {U W : X.Etale} {x y : Label A U}

/-- Multiply global sections by the given chart multiplication. -/
def times (D : Structure A) {U : X.Etale} {x y : Label A U}
    (s : D.Sections x) (t : D.Sections y) : D.Sections (x * y) :=
  ((D.chart U).multiplication x y).hom.app ⊤ (localTensor _ _ ⊤ s t)

/-- Scaling two sections on the same chart by `r` and `v` scales their product by `r * v`. -/
theorem times_smul (s : D.Sections x) (t : D.Sections y) (r v : Γ(U.left, ⊤)) :
    D.times (r • s) (v • t) = (r * v) • D.times s t := by
  unfold times
  rw [← Hom.app_smul, mul_smul]
  exact congrArg _ ((SheafTensorSections.tensorSection_smul_left U.left _ _ ⊤ r s (v • t)).trans
    (congrArg (r • ·) (SheafTensorSections.tensorSection_smul_right U.left _ _ ⊤ v s t)))

private theorem move_times (s : D.Sections x) (t : D.Sections y) (i : W ⟶ U) :
    D.move i rfl (D.times s t) =
      (eqToHom (congrArg (D.chart W).module (map_mul (A.obj.map i.op).hom x y).symm)).app ⊤
        (D.times (D.move i rfl s) (D.move i rfl t)) := by
  unfold move times TestSection.eval
  simp only [eqToHom_refl, Category.comp_id]
  rw [← map_localPullbackOn, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
    D.reindex_multiplication, Hom.comp_app, Hom.comp_app, Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    comparison_apply, localTensor_map]

namespace BasisAt

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For bases of the same target label on one
neighborhood with equal source labels, if the second frame is `x` times the transported first
frame, the second target vector is the first scaled by the pullback of `x` to the test. -/
theorem target_scale (s t : D.BasisAt f b p P) (h : s.label = t.label)
    {x : Γ(P.1.left, ⊤)}
    (e : t.vec = x • (eqToHom (congrArg (D.chart P.1).module h)).app ⊤ s.vec) :
    t.target = P.base.appTop x • s.target := by
  rcases s with ⟨a, s, hs, hv⟩
  rcases t with ⟨c, t, ht, hw⟩
  dsimp only at h e
  subst c
  apply Basis.vec_ratio
  let h := ConcreteCategory.congr_hom (A.obj.map_id (op P.1)) a
  refine ⟨P, 𝟙 P, 𝟙 P, a, h, h, x, ?_, rfl⟩
  exact (D.move_id t).trans (e.trans (congrArg (x • ·) (D.move_id s).symm))

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For bases on a common neighborhood with equal
target and source labels, if transport identifies the source frames, transport along the target
label equality identifies their target vectors. -/
theorem target_cast (s : D.BasisAt f a p P) (t : D.BasisAt f b p P)
    (e : a = b) (h : s.label = t.label)
    (k : (eqToHom (congrArg (D.chart P.1).module h)).app ⊤ s.vec = t.vec) :
    TestSection.map p (eqToHom (congrArg (D.inverseLine f (V := V)) e)) s.target =
      t.target := by
  subst b
  have h' := s.target_scale t h (x := 1) (by rw [one_smul, k])
  rw [eqToHom_refl, TestSection.map_id, h', map_one, one_smul]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Multiply two bases on a common source
neighborhood by multiplying their source labels and frames to present the product of the target
labels on the same neighborhood. -/
def prod (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) : D.BasisAt f (a * b) p P where
  label := s.label * t.label
  vec := D.times s.vec t.vec
  frame := isFrameOn_iso_app _ (frame_tensor s.frame t.frame)
  valid := presents_mul s.valid t.valid

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Restricting two bases along the same
refinement before multiplying them preserves the target vector of their product. -/
theorem target_prod_restrict (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) (i : Q ⟶ P) :
    ((s.restrict i).prod (t.restrict i)).target = (s.prod t).target := by
  let k := (map_mul (A.obj.map i.1.op).hom s.label t.label).symm
  have he := target_cast ((s.restrict i).prod (t.restrict i)) ((s.prod t).restrict i)
    rfl k (move_times s.vec t.vec i.1).symm
  rwa [eqToHom_refl, TestSection.map_id, target_restrict] at he

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For two pairs of bases on one neighborhood
with the same respective source and target labels, there are two functions on the test scaling
the first pair of target vectors to the second. Their product scales the target vector of the
first product to that of the second. -/
theorem prod_scale (s s' : D.BasisAt f a p P) (t t' : D.BasisAt f b p P)
    (h : s.label = s'.label) (k : t.label = t'.label) :
    ∃ x y : Γ(Y, ⊤), s'.target = x • s.target ∧ t'.target = y • t.target ∧
      (s'.prod t').target = (x * y) • (s.prod t).target := by
  obtain ⟨r, hr⟩ := (isFrameOn_iso_app
    (eqToHom (congrArg (D.chart P.1).module h)) s.frame).bijective_self.2 s'.vec
  obtain ⟨v, hv⟩ := (isFrameOn_iso_app
    (eqToHom (congrArg (D.chart P.1).module k)) t.frame).bijective_self.2 t'.vec
  refine ⟨_, _, s.target_scale s' h hr.symm, t.target_scale t' k hv.symm, ?_⟩
  rw [← map_mul]
  apply target_scale _ _ (congrArg₂ (· * ·) h k)
  rcases s with ⟨l, s, hs, ls⟩
  rcases t with ⟨m, t, ht, lt⟩
  rcases s' with ⟨l', s', hs', ls'⟩
  rcases t' with ⟨m', t', ht', lt'⟩
  dsimp only at h k hr hv
  subst l' m'
  change r • s = s' at hr
  change v • t = t' at hv
  change D.times s' t' = (r * v) • D.times s t
  rw [← hr, ← hv, times_smul]

end BasisAt
end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
