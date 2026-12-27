/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Window
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# The two images in cyclic homology

Over a field, when the outer endpoints of a page window give zero and the full cyclic
homology in the required degrees, identify its image quotient with the
graded step of the given filtration on cyclic homology.
-/

public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Limits HomologicalComplex
open MathlibExt.HomologicalAlgebra.FilteredCochainSpectralSequence
open DGCyclicMixedModels DGCyclicHodgeModels

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [Field k]

section Ranges

variable {X Y Z R S T : ModuleCat.{u} k}

private def rangeIso (f : X ⟶ Z) (r : R ⟶ T) (u : R ≅ X) (w : Z ≅ T)
    (h : u.hom ≫ f ≫ w.hom = r) :
    image f ≅ ModuleCat.of k (LinearMap.range r.hom) :=
  im.mapIso (Arrow.isoMk (f := Arrow.mk f) (g := Arrow.mk r) u.symm w
    (by change u.inv ≫ r = f ≫ w.hom; rw [← h, Iso.inv_hom_id_assoc])) ≪≫
    ModuleCat.imageIsoRange r

private lemma rangeIso_subtype (f : X ⟶ Z) (r : R ⟶ T) (u : R ≅ X) (w : Z ≅ T)
    (h : u.hom ≫ f ≫ w.hom = r) :
    (rangeIso f r u w h).hom ≫ ModuleCat.ofHom (LinearMap.range r.hom).subtype =
      image.ι f ≫ w.hom := by
  rw [rangeIso, Iso.trans_hom, Category.assoc, ModuleCat.imageIsoRange_hom_subtype]
  exact image.map_ι (Arrow.isoMk (f := Arrow.mk f) (g := Arrow.mk r) u.symm w
    (by change u.inv ≫ r = f ≫ w.hom; rw [← h, Iso.inv_hom_id_assoc])).hom

private def nestedQuotient (a : X ⟶ Y) (b : Y ⟶ Z) (r : R ⟶ T) (s : S ⟶ T)
    (u : R ≅ X) (v : S ≅ Y) (w : Z ≅ T)
    (h : u.hom ≫ (a ≫ b) ≫ w.hom = r) (g : v.hom ≫ b ≫ w.hom = s) :
    cokernel (imageCompMap a b) ≅ ModuleCat.of k
      (LinearMap.range s.hom ⧸ (LinearMap.range r.hom).comap (LinearMap.range s.hom).subtype) := by
  let P := rangeIso (a ≫ b) r u w h
  let Q := rangeIso b s v w g
  let d := P.inv ≫ imageCompMap a b ≫ Q.hom
  have hd : d ≫ ModuleCat.ofHom (LinearMap.range s.hom).subtype =
      ModuleCat.ofHom (LinearMap.range r.hom).subtype := by
    apply (cancel_epi P.hom).mp
    rw [← Category.assoc, show P.hom ≫ d = imageCompMap a b ≫ Q.hom from
      P.hom_inv_id_assoc _, Category.assoc, rangeIso_subtype,
      ← Category.assoc, imageCompMap_ι,
      rangeIso_subtype]
  have he : LinearMap.range d.hom =
      (LinearMap.range r.hom).comap (LinearMap.range s.hom).subtype := by
    have hval (x : LinearMap.range r.hom) : (d.hom x).val = x.val :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hd) x
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change (d.hom x).val ∈ LinearMap.range r.hom
      rw [hval]
      exact x.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext (hval _)⟩
  refine cokernel.mapIso (imageCompMap a b) d P Q (by simp [d]) ≪≫
    ModuleCat.cokernelIsoRangeQuotient d ≪≫ ?_
  exact eqToIso (by rw [he])

end Ranges

variable {A : DGAlgebra k} {M : HochschildMixedModel A}
  {C : PolynomialCyclicModel M} (H : HodgeFiltrationModel C)

private abbrev homologyQuotient (i j n : ℤ) : ModuleCat.{u} k := ModuleCat.of k
    (LinearMap.range (homologyMap (into H i) n).hom ⧸
      (LinearMap.range (homologyMap (into H j) n).hom).comap
        (LinearMap.range (homologyMap (into H i) n).hom).subtype)

private def intervalQuotient {a b c d : OrderDual ℤ} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (n : ℤ) (ha : 0 < OrderDual.ofDual a)
    (hd : IsIso (homologyMap (into H (OrderDual.ofDual d)) n)) :
    cokernel (imageCompMap
      (extendRight (cohomologicalSpectralObject H.filtered) f g n)
      (extendRight (cohomologicalSpectralObject H.filtered) (f ≫ g) h n)) ≅
    homologyQuotient H (OrderDual.ofDual c) (OrderDual.ofDual b) n := by
  have := rightEdge_iso H f n ha
  have := rightEdge_iso H (f ≫ g) n ha
  have := fromInterval_iso H ((f ≫ g) ≫ h) ha n hd
  refine nestedQuotient _ _ (homologyMap (into H (OrderDual.ofDual b)) n)
    (homologyMap (into H (OrderDual.ofDual c)) n) (asIso (rightEdge H f n))
    (asIso (rightEdge H (f ≫ g) n)) (asIso (fromInterval H ((f ≫ g) ≫ h) ha n)) ?_ ?_ <;>
      simp only [asIso_hom, Category.assoc, extend_fromInterval, edge_fromInterval]

/-- Over a field, suppose the cohomology of the Hochschild total vanishes above `b`.
On every page at least `threshold p q b`, the native term in bidegree `(p, q)` is isomorphic
to step `-p` of the graded cyclic homology in degree `-(p + q)`. -/
def pageIso {b : ℤ} (hb : ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i))
    (p q r : ℤ) (hr : 1 ≤ r) (h : threshold p q b ≤ r) :
    ((hodgeSpectralSequence H).page r hr).X (p, q) ≅ gradedCyclicHomology H (-p) (-(p + q)) := by
  obtain ⟨ha, hp, hm⟩ := threshold_spec h
  refine pageWindow H p q r hr ≪≫ intervalQuotient H
    (homOfLE (coreE1.le₀₁ r (p, q) hr)) (homOfLE (coreE1.le₁₂ (p, q)))
    (homOfLE (coreE1.le₂₃ r (p, q) hr)) (p + q) ha (into_iso H _ _ hp hb hm) ≪≫ ?_
  change homologyQuotient H p (p + 1) (p + q) ≅
    homologyQuotient H (- -p) (-(-p - 1)) (- -(p + q))
  rw [neg_neg, neg_neg, show -(-p - 1) = p + 1 by omega]

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
