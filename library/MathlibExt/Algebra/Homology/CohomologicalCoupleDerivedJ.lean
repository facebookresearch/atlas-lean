/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivedK

/-!
# The actual descended j map of an exact-couple stage

The original exact row makes its incoming-to-cycles map epic. The shifted
third exact triangle proves this map is the cokernel of k. The actual j
cycle class kills k and therefore descends through that native cokernel.
The final index transport is the explicit commutative-group shift equality.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

private lemma downMap_add_comp_eqToHom {κ : Type*} [AddCommGroup κ] {s : κ}
    (D : κ → C) (iUp : ∀ y, D (y + s) ⟶ D y) (x : κ) :
    downMap s D iUp (x + s) ≫ eqToHom (congrArg D (add_sub_cancel_right x s)) = iUp x := by
  have h (y : κ) (hy : y = x) :
      (eqToHom (congrArg (fun t => D (t + s)) hy.symm) ≫ iUp y) ≫
        eqToHom (congrArg D hy) = iUp x := by
    subst y
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h (x + s - s) (add_sub_cancel_right x s)

lemma Stage.k_add_iUp {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.k (x + s) ≫ S.iUp x = 0 := by
  let f := downMap s S.D S.iUp (x + s)
  let e : S.D (x + s - s) ⟶ S.D x := eqToHom (congrArg S.D (add_sub_cancel_right x s))
  have h : f ≫ e = S.iUp x := downMap_add_comp_eqToHom S.D S.iUp x
  have hz : S.k (x + s) ≫ f = 0 := S.k_down (x + s)
  exact Eq.trans (congrArg (fun g => S.k (x + s) ≫ g) h.symm)
    (Eq.trans (Category.assoc (S.k (x + s)) f e).symm
      (Eq.trans (congrArg (fun g => g ≫ e) hz) Limits.zero_comp))

lemma Stage.k_add_iUp_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (ShortComplex.mk (S.k (x + s)) (S.iUp x) (S.k_add_iUp x)).Exact := by
  let T : ShortComplex C := ShortComplex.mk (S.k (x + s))
    (downMap s S.D S.iUp (x + s)) (S.k_down (x + s))
  let U : ShortComplex C := ShortComplex.mk (S.k (x + s)) (S.iUp x) (S.k_add_iUp x)
  let e : S.D (x + s - s) ≅ S.D x := eqToIso (congrArg S.D (add_sub_cancel_right x s))
  let φ : T ≅ U := ShortComplex.isoMk (Iso.refl (S.E (x + s))) (Iso.refl (S.D (x + s))) e
    (by
      change 𝟙 (S.E (x + s)) ≫ S.k (x + s) = S.k (x + s) ≫ 𝟙 (S.D (x + s))
      exact Eq.trans (Category.id_comp (S.k (x + s))) (Category.comp_id (S.k (x + s))).symm)
    (by
      change 𝟙 (S.D (x + s)) ≫ S.iUp x = downMap s S.D S.iUp (x + s) ≫ e.hom
      exact Eq.trans (Category.id_comp (S.iUp x)) (downMap_add_comp_eqToHom S.D S.iUp x).symm)
  exact ShortComplex.exact_of_iso φ (S.exact_k_down (x + s))

lemma Stage.k_add_toCycles {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.k (x + s) ≫ (S.row x).toCycles = 0 := by
  let R := S.row x
  let f : S.D (x + s) ⟶ R.cycles := R.toCycles
  let i : R.cycles ⟶ S.D x := R.iCycles
  let k := S.k (x + s)
  have hfi : f ≫ i = S.iUp x := R.toCycles_i
  have hz : (0 : S.E (x + s) ⟶ R.cycles) ≫ i = 0 := Limits.zero_comp
  have hk : (k ≫ f) ≫ i = 0 :=
    Eq.trans (Category.assoc k f i)
      (Eq.trans (congrArg (fun g => k ≫ g) hfi) (S.k_add_iUp x))
  exact (cancel_mono R.iCycles).1 (Eq.trans hk hz.symm)

noncomputable def Stage.rowCyclesShortComplex {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) : ShortComplex C :=
  ShortComplex.mk (S.k (x + s)) (S.row x).toCycles (S.k_add_toCycles x)

lemma Stage.rowCyclesShortComplex_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (S.rowCyclesShortComplex x).Exact := by
  let R : ShortComplex C :=
    ShortComplex.mk (S.k (x + s)) (S.iUp x) (S.k_add_iUp x)
  let φ : S.rowCyclesShortComplex x ⟶ R :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (S.row x).iCycles
      (by simp only [Stage.rowCyclesShortComplex, R, Category.id_comp, Category.comp_id])
      (by
        let f : S.D (x + s) ⟶ (S.row x).cycles := (S.row x).toCycles
        let i : (S.row x).cycles ⟶ S.D x := (S.row x).iCycles
        change 𝟙 (S.D (x + s)) ≫ S.iUp x = f ≫ i
        have hi : f ≫ i = S.iUp x := (S.row x).toCycles_i
        exact Eq.trans (Category.id_comp (S.iUp x)) hi.symm)
  letI : Epi φ.τ₁ := by
    change Epi (𝟙 _)
    infer_instance
  letI : IsIso φ.τ₂ := by
    change IsIso (𝟙 _)
    infer_instance
  letI : Mono φ.τ₃ := by
    change Mono (S.row x).iCycles
    infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (S.k_add_iUp_exact x)

noncomputable def Stage.rowCyclesIsCokernel {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    IsColimit (CokernelCofork.ofπ (S.row x).toCycles (S.k_add_toCycles x)) := by
  letI : Epi (S.rowCyclesShortComplex x).g := by
    change Epi (S.row x).toCycles
    exact (S.row_exact x).epi_toCycles
  exact (S.rowCyclesShortComplex_exact x).gIsCokernel

private lemma incomingCyclesClass_zero {κ : Type*} {c : ComplexShape κ}
    (K : HomologicalComplex C c) (i j : κ) (hij : c.Rel i j) :
    K.liftCycles (K.d i j) (c.next j) rfl (K.d_comp_d i j (c.next j)) ≫
      K.homologyπ j = 0 := by
  obtain rfl := c.prev_eq' hij
  have hLift :
      K.liftCycles (K.d (c.prev j) j) (c.next j) rfl
          (K.d_comp_d (c.prev j) j (c.next j)) = (K.sc j).toCycles := by
    apply (cancel_mono (K.iCycles j)).mp
    rw [HomologicalComplex.liftCycles_i]
    change K.d (c.prev j) j = (K.sc j).toCycles ≫ (K.sc j).iCycles
    exact (K.sc j).toCycles_i.symm
  rw [hLift]
  change (K.sc j).toCycles ≫ (K.sc j).homologyπ = 0
  exact (K.sc j).toCycles_comp_homologyπ

lemma Stage.k_jCycleClass {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.k x ≫ S.jCycleClass x = 0 := by
  let K := S.page
  let y := x + a
  let z := (ComplexShape.up' a).next y
  have hj : S.j x ≫ K.d y z = 0 :=
    HomologicalComplex.ofSquareZeroFactorizations_j_comp_d a S.E S.D S.k S.j S.j_k x z
  let f : S.D x ⟶ K.cycles y := K.liftCycles (S.j x) z rfl hj
  let g : S.E x ⟶ K.cycles y := K.liftCycles (K.d x y) z rfl (K.d_comp_d x y z)
  let e : K.cycles y ⟶ S.E y := K.iCycles y
  have hf : f ≫ e = S.j x := K.liftCycles_i (S.j x) z rfl hj
  have hg : g ≫ e = K.d x y := K.liftCycles_i (K.d x y) z rfl (K.d_comp_d x y z)
  have hd : K.d x y = S.k x ≫ S.j x :=
    HomologicalComplex.ofSquareZeroFactorizations_d_step a S.E S.D S.k S.j S.j_k x
  have hfg : S.k x ≫ f = g :=
    (cancel_mono (K.iCycles y)).1
      (Eq.trans (Category.assoc (S.k x) f e)
        (Eq.trans (congrArg (fun t => S.k x ≫ t) hf) (Eq.trans hd.symm hg.symm)))
  change S.k x ≫ (f ≫ K.homologyπ y) = 0
  exact Eq.trans (Category.assoc (S.k x) f (K.homologyπ y)).symm
    (Eq.trans (congrArg (fun t => t ≫ K.homologyπ y) hfg)
      (incomingCyclesClass_zero K x y (by rfl)))

noncomputable def Stage.nextJUnshifted {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextD x ⟶ S.nextE ((x + s) + a) :=
  (S.rowCyclesIsCokernel x).desc
    (CokernelCofork.ofπ (S.jCycleClass (x + s)) (S.k_jCycleClass (x + s)))

lemma Stage.toCycles_nextJUnshifted {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (S.row x).toCycles ≫ S.nextJUnshifted x = S.jCycleClass (x + s) := by
  unfold Stage.nextJUnshifted
  exact (S.rowCyclesIsCokernel x).fac
    (CokernelCofork.ofπ (S.jCycleClass (x + s)) (S.k_jCycleClass (x + s)))
    WalkingParallelPair.one

noncomputable def Stage.nextJ {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextD x ⟶ S.nextE (x + (a + s)) :=
  S.nextJUnshifted x ≫ eqToHom (congrArg S.nextE
    ((add_right_comm x s a).trans (add_assoc x a s)))

lemma Stage.toCycles_nextJ {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (S.row x).toCycles ≫ S.nextJ x =
      S.jCycleClass (x + s) ≫ eqToHom (congrArg S.nextE
        ((add_right_comm x s a).trans (add_assoc x a s))) := by
  let R := S.row x
  let f : S.D (x + s) ⟶ R.cycles := R.toCycles
  let j : R.cycles ⟶ S.nextE ((x + s) + a) := S.nextJUnshifted x
  let e : S.nextE ((x + s) + a) ⟶ S.nextE (x + (a + s)) :=
    eqToHom (congrArg S.nextE ((add_right_comm x s a).trans (add_assoc x a s)))
  change f ≫ j ≫ e = S.jCycleClass (x + s) ≫ e
  have hj : f ≫ j = S.jCycleClass (x + s) := S.toCycles_nextJUnshifted x
  exact Eq.trans (Category.assoc f j e).symm (congrArg (fun t => t ≫ e) hj)

end CategoryTheory.CohomologicalCouple
