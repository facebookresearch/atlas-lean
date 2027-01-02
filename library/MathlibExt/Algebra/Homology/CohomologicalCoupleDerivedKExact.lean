/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivedJ

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

open HomologicalComplex in
theorem Stage.nextK_down_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    ∃ h : S.nextK x ≫ downMap s S.nextD S.nextIUp x = 0,
      (ShortComplex.mk (S.nextK x)
        (downMap s S.nextD S.nextIUp x) h).Exact := by
  let t := x - s
  let H := S.page.sc x
  let ι (u : κ) : S.nextD u ⟶ S.D u := (S.row u).iCycles
  let d : S.D x ⟶ S.D t := downMap s S.D S.iUp x
  let d' : S.nextD x ⟶ S.nextD t := downMap s S.nextD S.nextIUp x
  let k := S.k x
  let k' := S.nextK x
  let p : H.cycles ⟶ S.nextE x := H.homologyπ
  let c : H.cycles ⟶ S.E x := S.page.iCycles x
  have hI : S.nextIUp t ≫ ι t = ι (t + s) ≫ S.iUp t := by
    dsimp only [Stage.nextIUp, ι]
    exact (S.row t).liftCycles_i _ _
  have htransport (u v : κ) (h : u = v) :
      eqToHom (C := C) (congrArg S.nextD h).symm ≫ ι u =
        ι v ≫ eqToHom (C := C) (congrArg S.D h).symm := by
    cases h
    change 𝟙 (S.nextD u) ≫ ι u = ι u ≫ 𝟙 (S.D u)
    exact Eq.trans (Category.id_comp (ι u)) (Category.comp_id (ι u)).symm
  have hidx : t + s = x := sub_add_cancel x s
  let a₀ : S.D x ⟶ S.D (t + s) := eqToHom (C := C) (congrArg S.D hidx).symm
  let a₁ : S.nextD x ⟶ S.nextD (t + s) := eqToHom (C := C) (congrArg S.nextD hidx).symm
  have hcast : a₁ ≫ ι (t + s) = ι x ≫ a₀ := htransport (t + s) x hidx
  have hdown : d' ≫ ι t = ι x ≫ d := by
    change (a₁ ≫ S.nextIUp t) ≫ ι t = ι x ≫ a₀ ≫ S.iUp t
    exact Eq.trans (Category.assoc a₁ (S.nextIUp t) (ι t))
      (Eq.trans (congrArg (fun f => a₁ ≫ f) hI)
        (Eq.trans (Category.assoc a₁ (ι (t + s)) (S.iUp t)).symm
          (Eq.trans (congrArg (fun f => f ≫ S.iUp t) hcast)
            (Category.assoc (ι x) a₀ (S.iUp t)))))
  have hk : p ≫ k' ≫ ι x = c ≫ k := S.nextK_characteristic x
  have hkd : (k' ≫ d') ≫ ι t = (k' ≫ ι x) ≫ d :=
    Eq.trans (Category.assoc k' d' (ι t)) (Eq.trans (congrArg (fun f => k' ≫ f) hdown)
      (Category.assoc k' (ι x) d).symm)
  have hzeroPage : p ≫ ((k' ≫ d') ≫ ι t) = 0 :=
    Eq.trans (congrArg (fun f => p ≫ f) hkd)
      (Eq.trans (Category.assoc p (k' ≫ ι x) d).symm
        (Eq.trans (congrArg (fun f => f ≫ d) hk)
          (Eq.trans (Category.assoc c k d)
            (Eq.trans (congrArg (fun f => c ≫ f) (S.k_down x)) Limits.comp_zero))))
  have hzPost : (0 : S.nextE x ⟶ S.nextD t) ≫ ι t = 0 := Limits.zero_comp
  have hzPre : p ≫ ((0 : S.nextE x ⟶ S.nextD t) ≫ ι t) = 0 :=
    Eq.trans (congrArg (fun f => p ≫ f) hzPost) Limits.comp_zero
  letI : Epi p := by
    change Epi H.homologyπ
    infer_instance
  have hzero : k' ≫ d' = 0 :=
    (cancel_mono (S.row t).iCycles).1 ((cancel_epi p).1 (Eq.trans hzeroPage hzPre.symm))
  refine ⟨hzero, ?_⟩
  let N : ShortComplex C := ShortComplex.mk k' d' hzero
  let O : ShortComplex C := ShortComplex.mk k d (S.k_down x)
  change N.Exact
  have hO : O.Exact := S.exact_k_down x
  let i₀ : N.X₂ ⟶ O.X₂ := ι x
  let i₁ : N.X₃ ⟶ O.X₃ := ι t
  have hSquare : N.g ≫ i₁ = i₀ ≫ O.g := hdown
  have hz : (N.iCycles ≫ i₀) ≫ O.g = 0 :=
    Eq.trans (Category.assoc N.iCycles i₀ O.g)
      (Eq.trans (congrArg (fun f => N.iCycles ≫ f) hSquare.symm)
        (Eq.trans (Category.assoc N.iCycles N.g i₁).symm
          (Eq.trans (congrArg (fun f => f ≫ i₁) N.iCycles_g) Limits.zero_comp)))
  let l : N.cycles ⟶ O.cycles := O.liftCycles (N.iCycles ≫ i₀) hz
  have hl : l ≫ O.iCycles = N.iCycles ≫ i₀ := O.liftCycles_i (N.iCycles ≫ i₀) hz
  letI : Epi O.toCycles := hO.epi_toCycles
  let P : C := pullback l O.toCycles
  let e : P ⟶ N.cycles := pullback.fst l O.toCycles
  let v : P ⟶ O.X₁ := pullback.snd l O.toCycles
  letI : Epi e := Abelian.epi_pullback_of_epi_g l O.toCycles
  have hpb : e ≫ l = v ≫ O.toCycles := pullback.condition (f := l) (g := O.toCycles)
  have hvLift : v ≫ O.f = (e ≫ l) ≫ O.iCycles :=
    Eq.trans (congrArg (fun f => v ≫ f) O.toCycles_i.symm)
      (Eq.trans (Category.assoc v O.toCycles O.iCycles).symm
        (congrArg (fun f => f ≫ O.iCycles) hpb.symm))
  have hv : v ≫ O.f = (e ≫ N.iCycles) ≫ i₀ :=
    Eq.trans hvLift (Eq.trans (Category.assoc e l O.iCycles)
      (Eq.trans (congrArg (fun f => e ≫ f) hl) (Category.assoc e N.iCycles i₀).symm))
  let vP : P ⟶ H.X₂ := v
  let j : O.X₂ ⟶ S.page.X (x + a) := S.j x
  have hiJ : i₀ ≫ j = 0 := (S.row x).iCycles_g
  have hd : S.page.d x (x + a) = O.f ≫ j :=
    ofSquareZeroFactorizations_d_step a S.E S.D S.k S.j S.j_k x
  have hvt : vP ≫ S.page.d x (x + a) = 0 :=
    Eq.trans (congrArg (fun f : S.page.X x ⟶ S.page.X (x + a) => vP ≫ f) hd)
      (Eq.trans (Category.assoc v O.f j).symm
        (Eq.trans (congrArg (fun f => f ≫ j) hv)
          (Eq.trans (Category.assoc (e ≫ N.iCycles) i₀ j)
            (Eq.trans (congrArg (fun f => (e ≫ N.iCycles) ≫ f) hiJ) Limits.comp_zero))))
  have hvNext (u : κ) (hu : u = x + a) : vP ≫ S.page.d x u = 0 := by
    subst u
    exact hvt
  have hvCycle : vP ≫ H.g = 0 :=
    hvNext ((ComplexShape.up' a).next x)
      ((ComplexShape.up' a).next_eq' (show (ComplexShape.up' a).Rel x (x + a) from rfl))
  let cP : P ⟶ H.cycles := H.liftCycles vP hvCycle
  have hcP : cP ≫ c = v := H.liftCycles_i vP hvCycle
  let y : P ⟶ N.X₁ := cP ≫ p
  have hproj : (y ≫ N.f) ≫ i₀ = (e ≫ N.iCycles) ≫ i₀ :=
    Eq.trans (Category.assoc y N.f i₀) (Eq.trans (Category.assoc cP p (N.f ≫ i₀))
      (Eq.trans (congrArg (fun f => cP ≫ f) hk)
        (Eq.trans (Category.assoc cP c O.f).symm
          (Eq.trans (congrArg (fun f => f ≫ O.f) hcP) hv))))
  have hyk : y ≫ N.f = e ≫ N.iCycles := (cancel_mono (S.row x).iCycles).1 hproj
  have hye : y ≫ N.toCycles = e :=
    (cancel_mono N.iCycles).1 (Eq.trans (Category.assoc y N.toCycles N.iCycles)
      (Eq.trans (congrArg (fun f => y ≫ f) N.toCycles_i) hyk))
  exact (ShortComplex.exact_iff_epi_toCycles (S := N)).2 (epi_of_epi_fac hye)

end CategoryTheory.CohomologicalCouple
