/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Zero homology cone legs for a limit with zero incoming differentials

When the incoming differentials vanish, stage homology is canonically isomorphic
to stage cycles. A cone on those homology objects therefore supplies compatible
maps to the evaluated complexes. Their lift is killed by the outgoing differential
at the limit. Exactness there makes that differential monic.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w uJ vJ

namespace HomologicalComplex

set_option Elab.async false

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {shape : ComplexShape ι} {J : Type uJ} [Category.{vJ} J]

private theorem isoHomologyπ_inv_naturality_of_zero_incoming
    {K L : HomologicalComplex C shape} (f : K ⟶ L) (i : ι)
    (hK : K.d (shape.prev i) i = 0) (hL : L.d (shape.prev i) i = 0) :
    homologyMap f i ≫ (L.isoHomologyπ (shape.prev i) i rfl hL).inv =
      (K.isoHomologyπ (shape.prev i) i rfl hK).inv ≫ cyclesMap f i := by
  apply (cancel_epi (K.homologyπ i)).1
  simp only [homologyπ_naturality_assoc, isoHomologyπ_hom_inv_id,
    Category.comp_id, isoHomologyπ_hom_inv_id_assoc]

/-- Every leg of a homology cone is zero when the incoming differentials vanish
and the original complex has zero homology at the evaluated limit. -/
theorem homologyCone_π_eq_zero_of_isLimit_eval
    (T : J ⥤ HomologicalComplex C shape) (c : Cone T) (i : ι)
    (hi : IsLimit ((eval C shape i).mapCone c))
    (hn : IsLimit ((eval C shape (shape.next i)).mapCone c))
    (hlimit : c.pt.d (shape.prev i) i = 0)
    (hstage : ∀ j : J, (T.obj j).d (shape.prev i) i = 0)
    (hzero : IsZero (c.pt.homology i)) (s : Cone (T ⋙ homologyFunctor C shape i))
    (j : J) : s.π.app j = 0 := by
  let fromHomology (k : J) : (T.obj k).homology i ⟶ (T.obj k).cycles i :=
    ((T.obj k).isoHomologyπ (shape.prev i) i rfl (hstage k)).inv
  let inclusion (k : J) : (T.obj k).cycles i ⟶ (T.obj k).X i := (T.obj k).iCycles i
  let comparison : T ⋙ homologyFunctor C shape i ⟶ T ⋙ eval C shape i :=
    { app := fun k => fromHomology k ≫ inclusion k
      naturality := by
        intro a b f
        let h := homologyMap (T.map f) i
        let z := cyclesMap (T.map f) i
        let g := (T.map f).f i
        change h ≫ (fromHomology b ≫ inclusion b) =
          (fromHomology a ≫ inclusion a) ≫ g
        have hπ : h ≫ fromHomology b = fromHomology a ≫ z :=
          isoHomologyπ_inv_naturality_of_zero_incoming (T.map f) i (hstage a) (hstage b)
        have hz : z ≫ inclusion b = inclusion a ≫ g := cyclesMap_i (T.map f) i
        exact (Category.assoc h (fromHomology b) (inclusion b)).symm.trans
          ((congrArg (fun k => k ≫ inclusion b) hπ).trans
            ((Category.assoc (fromHomology a) z (inclusion b)).trans
              ((congrArg (fun k => fromHomology a ≫ k) hz).trans
                (Category.assoc (fromHomology a) (inclusion a) g).symm))) }
  let liftedCone := (Cone.postcompose comparison).obj s
  let lift : s.pt ⟶ c.pt.X i := hi.lift liftedCone
  have fac (k : J) :
      lift ≫ (c.π.app k).f i = s.π.app k ≫ (fromHomology k ≫ inclusion k) :=
    hi.fac liftedCone k
  let d := c.pt.d i (shape.next i)
  have hd : lift ≫ d = 0 := by
    apply hn.hom_ext
    intro k
    let p := c.π.app k
    let dk := (T.obj k).d i (shape.next i)
    change (lift ≫ d) ≫ p.f (shape.next i) = 0 ≫ p.f (shape.next i)
    have hp : p.f i ≫ dk = d ≫ p.f (shape.next i) := p.comm i (shape.next i)
    have hcycles : inclusion k ≫ dk = 0 := (T.obj k).iCycles_d i (shape.next i)
    have h₁ : (lift ≫ d) ≫ p.f (shape.next i) = lift ≫ (d ≫ p.f (shape.next i)) :=
      Category.assoc lift d _
    have h₂ : lift ≫ (d ≫ p.f (shape.next i)) = lift ≫ (p.f i ≫ dk) :=
      congrArg (fun g => lift ≫ g) hp.symm
    have h₃ : lift ≫ (p.f i ≫ dk) = (lift ≫ p.f i) ≫ dk :=
      (Category.assoc lift (p.f i) dk).symm
    have h₄ : (lift ≫ p.f i) ≫ dk = (s.π.app k ≫ (fromHomology k ≫ inclusion k)) ≫ dk :=
      congrArg (fun g => g ≫ dk) (fac k)
    have h₅ : (s.π.app k ≫ (fromHomology k ≫ inclusion k)) ≫ dk = 0 := by
      simp only [Category.assoc, hcycles, comp_zero]
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans zero_comp.symm))))
  have hexact : (c.pt.sc i).Exact := (c.pt.sc i).exact_iff_isZero_homology.mpr hzero
  have hf : (c.pt.sc i).f = 0 := hlimit
  have : Mono d := ((c.pt.sc i).exact_iff_mono hf).mp hexact
  have hlift : lift = 0 := (cancel_mono d).1 (hd.trans zero_comp.symm)
  have hleg : s.π.app j ≫ (fromHomology j ≫ inclusion j) = 0 :=
    (fac j).symm.trans ((congrArg (fun g => g ≫ (c.π.app j).f i) hlift).trans zero_comp)
  have : Mono (fromHomology j ≫ inclusion j) :=
    inferInstanceAs (Mono (((T.obj j).isoHomologyπ (shape.prev i) i rfl (hstage j)).inv ≫
      (T.obj j).iCycles i))
  exact (cancel_mono (fromHomology j ≫ inclusion j)).1 (hleg.trans zero_comp.symm)

/-- The same cone-leg criterion when evaluation preserves the specified complex limit. -/
theorem homologyCone_π_eq_zero_of_isLimit
    (T : J ⥤ HomologicalComplex C shape) (c : Cone T) (hc : IsLimit c) (i : ι)
    [PreservesLimit T (eval C shape i)] [PreservesLimit T (eval C shape (shape.next i))]
    (hlimit : c.pt.d (shape.prev i) i = 0)
    (hstage : ∀ j : J, (T.obj j).d (shape.prev i) i = 0)
    (hzero : IsZero (c.pt.homology i)) (s : Cone (T ⋙ homologyFunctor C shape i))
    (j : J) : s.π.app j = 0 :=
  homologyCone_π_eq_zero_of_isLimit_eval T c i
    (isLimitOfPreserves (eval C shape i) hc) (isLimitOfPreserves (eval C shape (shape.next i)) hc)
    hlimit hstage hzero s j

end HomologicalComplex
