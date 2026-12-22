/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivedExactJK

/-!
# Exactness of the actual derived inclusion and j map

Three finite epi covers lift a kernel witness through the original inclusion,
through the current page homology cokernel, and through the original exact row.
The difference of the two representatives is a row cycle. Its factorization
proves exactness, with the final index transported by an actual isomorphism.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

private lemma Stage.nextIUp_i {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextIUp x ≫ (S.row x).iCycles = (S.row (x + s)).iCycles ≫ S.iUp x := by
  unfold Stage.nextIUp
  exact (S.row x).liftCycles_i _ _

private lemma Stage.toCycles_nextIUp {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (S.row (x + s)).toCycles ≫ S.nextIUp x = S.iUp (x + s) ≫ (S.row x).toCycles := by
  let t := x + s
  let R := S.row x
  let T := S.row t
  let c : S.D t ⟶ R.cycles := R.toCycles
  let d : S.D (t + s) ⟶ T.cycles := T.toCycles
  let e : R.cycles ⟶ S.D x := R.iCycles
  let f : T.cycles ⟶ S.D t := T.iCycles
  let i : T.cycles ⟶ R.cycles := S.nextIUp x
  have hi : i ≫ e = f ≫ S.iUp x := S.nextIUp_i x
  have hc : c ≫ e = S.iUp x := R.toCycles_i
  have hd : d ≫ f = S.iUp t := T.toCycles_i
  have hl : (d ≫ i) ≫ e = S.iUp t ≫ S.iUp x :=
    Eq.trans (Category.assoc d i e) (Eq.trans (congrArg (fun g => d ≫ g) hi)
      (Eq.trans (Category.assoc d f (S.iUp x)).symm (congrArg (fun g => g ≫ S.iUp x) hd)))
  have hr : (S.iUp t ≫ c) ≫ e = S.iUp t ≫ S.iUp x :=
    Eq.trans (Category.assoc (S.iUp t) c e) (congrArg (fun g => S.iUp t ≫ g) hc)
  exact (cancel_mono R.iCycles).1 (Eq.trans hl hr.symm)

private lemma Stage.iUp_jCycleClass {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (t : κ) :
    S.iUp t ≫ S.jCycleClass t = 0 := by
  let u := t + a
  let z := (ComplexShape.up' a).next u
  let H := S.page.sc u
  let j : S.D t ⟶ S.page.X u := S.j t
  have hj : j ≫ S.page.d u z = 0 :=
    HomologicalComplex.ofSquareZeroFactorizations_j_comp_d a S.E S.D S.k S.j S.j_k t z
  let l : S.D t ⟶ H.cycles := S.page.liftCycles j z rfl hj
  let c : H.cycles ⟶ S.page.X u := S.page.iCycles u
  let i := S.iUp t
  have hl : l ≫ c = j := S.page.liftCycles_i j z rfl hj
  have hij : i ≫ j = 0 := S.iUp_j t
  have hz : (0 : S.D (t + s) ⟶ H.cycles) ≫ c = 0 := Limits.zero_comp
  have hi : i ≫ l = 0 :=
    (cancel_mono (S.page.iCycles u)).1 (Eq.trans (Category.assoc i l c)
      (Eq.trans (congrArg (fun f => i ≫ f) hl) (Eq.trans hij hz.symm)))
  change i ≫ l ≫ H.homologyπ = 0
  exact Eq.trans (Category.assoc i l H.homologyπ).symm
    (Eq.trans (congrArg (fun f => f ≫ H.homologyπ) hi) Limits.zero_comp)

private lemma Stage.nextIUp_nextJUnshifted_zero {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextIUp x ≫ S.nextJUnshifted x = 0 := by
  let t := x + s
  let R := S.row x
  let T := S.row t
  let c : S.D t ⟶ R.cycles := R.toCycles
  let d : S.D (t + s) ⟶ T.cycles := T.toCycles
  let i : T.cycles ⟶ R.cycles := S.nextIUp x
  let j : R.cycles ⟶ S.nextE (t + a) := S.nextJUnshifted x
  have hi : d ≫ i = S.iUp t ≫ c := S.toCycles_nextIUp x
  have hj : c ≫ j = S.jCycleClass t := S.toCycles_nextJUnshifted x
  have h : d ≫ i ≫ j = 0 :=
    Eq.trans (Category.assoc d i j).symm (Eq.trans (congrArg (fun f => f ≫ j) hi)
      (Eq.trans (Category.assoc (S.iUp t) c j)
        (Eq.trans (congrArg (fun f => S.iUp t ≫ f) hj) (S.iUp_jCycleClass t))))
  have hz : d ≫ (0 : T.cycles ⟶ S.nextE (t + a)) = 0 := Limits.comp_zero
  letI : Epi T.toCycles := (S.row_exact t).epi_toCycles
  exact (cancel_epi T.toCycles).1 (Eq.trans h hz.symm)

private lemma transport_d {κ : Type*} {c : ComplexShape κ}
    (K : HomologicalComplex C c) {i i' : κ} (h : i = i') (j : κ) :
    eqToHom (congrArg K.X h) ≫ K.d i' j = K.d i j := by
  cases h
  simp only [eqToHom_refl, Category.id_comp]

private lemma Stage.nextIUp_nextJUnshifted_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (ShortComplex.mk (S.nextIUp x) (S.nextJUnshifted x)
      (S.nextIUp_nextJUnshifted_zero x)).Exact := by
  let t := x + s
  let u := t + a
  let N : ShortComplex C :=
    ShortComplex.mk (S.nextIUp x) (S.nextJUnshifted x) (S.nextIUp_nextJUnshifted_zero x)
  let R := S.row x
  let O := S.row t
  let H := S.page.sc u
  let p : O.X₂ ⟶ N.X₂ := R.toCycles
  letI : Epi p := by
    change Epi R.toCycles
    exact (S.row_exact x).epi_toCycles
  let P₁ := pullback N.iCycles p
  let e₁ : P₁ ⟶ N.cycles := pullback.fst N.iCycles p
  let v₁ : P₁ ⟶ O.X₂ := pullback.snd N.iCycles p
  letI : Epi e₁ := Abelian.epi_pullback_of_epi_g N.iCycles p
  have h₁ : v₁ ≫ p = e₁ ≫ N.iCycles := (pullback.condition (f := N.iCycles) (g := p)).symm
  let z := (ComplexShape.up' a).next u
  let j : O.X₂ ⟶ S.page.X u := O.g
  have hj : j ≫ S.page.d u z = 0 :=
    HomologicalComplex.ofSquareZeroFactorizations_j_comp_d a S.E S.D S.k S.j S.j_k t z
  let l : O.X₂ ⟶ H.cycles := S.page.liftCycles j z rfl hj
  let c : H.cycles ⟶ O.X₃ := S.page.iCycles u
  let π : H.cycles ⟶ N.X₃ := H.homologyπ
  have hl : l ≫ c = O.g := S.page.liftCycles_i j z rfl hj
  have hJ : p ≫ N.g = l ≫ π := S.toCycles_nextJUnshifted x
  have hN : N.iCycles ≫ N.g = 0 := N.iCycles_g
  have hv₁ : (v₁ ≫ p) ≫ N.g = 0 :=
    Eq.trans (congrArg (fun f => f ≫ N.g) h₁) (Eq.trans (Category.assoc e₁ N.iCycles N.g)
      (Eq.trans (congrArg (fun f => e₁ ≫ f) hN) Limits.comp_zero))
  have hv : (v₁ ≫ l) ≫ H.homologyπ = 0 :=
    Eq.trans (Category.assoc v₁ l π) (Eq.trans (congrArg (fun f => v₁ ≫ f) hJ.symm)
      (Eq.trans (Category.assoc v₁ p N.g).symm hv₁))
  let B : ShortComplex C := ShortComplex.mk H.toCycles H.homologyπ H.toCycles_comp_homologyπ
  have hB : B.Exact :=
    ((ShortComplex.exact_and_epi_g_iff_g_is_cokernel (S := B)).mpr
      ⟨H.homologyIsCokernel⟩).1
  letI : Epi B.toCycles := hB.epi_toCycles
  let w₂ : P₁ ⟶ B.cycles := B.liftCycles (v₁ ≫ l) hv
  let P₂ := pullback w₂ B.toCycles
  let e₂ : P₂ ⟶ P₁ := pullback.fst w₂ B.toCycles
  let v₂ : P₂ ⟶ H.X₁ := pullback.snd w₂ B.toCycles
  letI : Epi e₂ := Abelian.epi_pullback_of_epi_g w₂ B.toCycles
  have hp₂ : e₂ ≫ w₂ = v₂ ≫ B.toCycles := pullback.condition (f := w₂) (g := B.toCycles)
  have hw₂ : w₂ ≫ B.iCycles = v₁ ≫ l := B.liftCycles_i (v₁ ≫ l) hv
  have hc₂ : B.toCycles ≫ B.iCycles = H.toCycles := B.toCycles_i
  have h₂a : (e₂ ≫ v₁) ≫ l = (e₂ ≫ w₂) ≫ B.iCycles :=
    Eq.trans (Category.assoc e₂ v₁ l) (Eq.trans (congrArg (fun f => e₂ ≫ f) hw₂.symm)
      (Category.assoc e₂ w₂ B.iCycles).symm)
  have h₂ : (e₂ ≫ v₁) ≫ l = v₂ ≫ H.toCycles :=
    Eq.trans h₂a (Eq.trans (congrArg (fun f => f ≫ B.iCycles) hp₂)
      (Eq.trans (Category.assoc v₂ B.toCycles B.iCycles) (congrArg (fun f => v₂ ≫ f) hc₂)))
  have hprev : (ComplexShape.up' a).prev u = t :=
    (ComplexShape.up' a).prev_eq' (show (ComplexShape.up' a).Rel t u from rfl)
  let q : H.X₁ ⟶ S.page.X t := eqToHom (congrArg S.page.X hprev)
  let b : P₂ ⟶ S.page.X t := v₂ ≫ q
  let k : S.page.X t ⟶ O.X₂ := S.k t
  have hq : q ≫ S.page.d t u = H.f := transport_d S.page hprev u
  have hb : b ≫ S.page.d t u = v₂ ≫ H.f :=
    Eq.trans (Category.assoc v₂ q (S.page.d t u)) (congrArg (fun f => v₂ ≫ f) hq)
  have hci : H.toCycles ≫ c = H.f := H.toCycles_i
  have hFromCycles : (e₂ ≫ v₁) ≫ O.g = v₂ ≫ H.f :=
    Eq.trans (congrArg (fun f => (e₂ ≫ v₁) ≫ f) hl.symm)
      (Eq.trans (Category.assoc (e₂ ≫ v₁) l c).symm
        (Eq.trans (congrArg (fun f => f ≫ c) h₂)
          (Eq.trans (Category.assoc v₂ H.toCycles c) (congrArg (fun f => v₂ ≫ f) hci))))
  have hd : S.page.d t u = k ≫ O.g :=
    HomologicalComplex.ofSquareZeroFactorizations_d_step a S.E S.D S.k S.j S.j_k t
  have hbProj : b ≫ S.page.d t u = (b ≫ k) ≫ O.g :=
    Eq.trans (congrArg (fun f => b ≫ f) hd) (Category.assoc b k O.g).symm
  have hproj : (e₂ ≫ v₁) ≫ O.g = (b ≫ k) ≫ O.g :=
    Eq.trans hFromCycles (Eq.trans hb.symm hbProj)
  let d : P₂ ⟶ O.X₂ := (e₂ ≫ v₁) - (b ≫ k)
  have hδ : d ≫ O.g = 0 :=
    Eq.trans (Preadditive.sub_comp (e₂ ≫ v₁) (b ≫ k) O.g)
      (Eq.trans (congrArg (fun f => f - ((b ≫ k) ≫ O.g)) hproj) (sub_self _))
  letI : Epi O.toCycles := (S.row_exact t).epi_toCycles
  let w₃ : P₂ ⟶ O.cycles := O.liftCycles d hδ
  let P₃ := pullback w₃ O.toCycles
  let e₃ : P₃ ⟶ P₂ := pullback.fst w₃ O.toCycles
  let v₃ : P₃ ⟶ O.X₁ := pullback.snd w₃ O.toCycles
  letI : Epi e₃ := Abelian.epi_pullback_of_epi_g w₃ O.toCycles
  have hp₃ : e₃ ≫ w₃ = v₃ ≫ O.toCycles := pullback.condition (f := w₃) (g := O.toCycles)
  have hw₃ : w₃ ≫ O.iCycles = d := O.liftCycles_i d hδ
  have h₃a : v₃ ≫ O.f = (e₃ ≫ w₃) ≫ O.iCycles :=
    Eq.trans (congrArg (fun f => v₃ ≫ f) O.toCycles_i.symm)
      (Eq.trans (Category.assoc v₃ O.toCycles O.iCycles).symm
        (congrArg (fun f => f ≫ O.iCycles) hp₃.symm))
  have h₃ : v₃ ≫ O.f = e₃ ≫ d :=
    Eq.trans h₃a (Eq.trans (Category.assoc e₃ w₃ O.iCycles) (congrArg (fun f => e₃ ≫ f) hw₃))
  let q₃ : O.X₁ ⟶ N.X₁ := O.toCycles
  let m : P₃ ⟶ N.X₁ := v₃ ≫ q₃
  let e : P₃ ⟶ N.cycles := e₃ ≫ e₂ ≫ e₁
  letI : Epi e := epi_comp' (inferInstance : Epi e₃)
    (epi_comp' (inferInstance : Epi e₂) (inferInstance : Epi e₁))
  have hI : q₃ ≫ N.f = O.f ≫ p := S.toCycles_nextIUp x
  have hkC : k ≫ p = 0 := S.k_add_toCycles x
  have hLeft : (e₂ ≫ v₁) ≫ p = (e₂ ≫ e₁) ≫ N.iCycles :=
    Eq.trans (Category.assoc e₂ v₁ p) (Eq.trans (congrArg (fun f => e₂ ≫ f) h₁)
      (Category.assoc e₂ e₁ N.iCycles).symm)
  have hRight : (b ≫ k) ≫ p = 0 :=
    Eq.trans (Category.assoc b k p) (Eq.trans (congrArg (fun f => b ≫ f) hkC) Limits.comp_zero)
  have hδp : d ≫ p = (e₂ ≫ e₁) ≫ N.iCycles :=
    Eq.trans (Preadditive.sub_comp (e₂ ≫ v₁) (b ≫ k) p)
      (Eq.trans (congrArg₂ (fun (f g : P₂ ⟶ N.X₂) => f - g) hLeft hRight) (sub_zero _))
  have hForward : m ≫ N.f = (v₃ ≫ O.f) ≫ p :=
    Eq.trans (Category.assoc v₃ q₃ N.f) (Eq.trans (congrArg (fun f => v₃ ≫ f) hI)
      (Category.assoc v₃ O.f p).symm)
  have hFinish : (e₃ ≫ d) ≫ p = e ≫ N.iCycles :=
    Eq.trans (Category.assoc e₃ d p) (Eq.trans (congrArg (fun f => e₃ ≫ f) hδp)
      (Category.assoc e₃ (e₂ ≫ e₁) N.iCycles).symm)
  have hm : m ≫ N.f = e ≫ N.iCycles :=
    Eq.trans hForward (Eq.trans (congrArg (fun f => f ≫ p) h₃) hFinish)
  have hmf : m ≫ N.toCycles = e :=
    (cancel_mono N.iCycles).1 (Eq.trans (Category.assoc m N.toCycles N.iCycles)
      (Eq.trans (congrArg (fun f => m ≫ f) N.toCycles_i) hm))
  have ht : Epi N.toCycles := epi_of_epi_fac hmf
  exact (ShortComplex.exact_iff_epi_toCycles (S := N)).mpr ht

lemma Stage.nextIUp_nextJ_zero {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextIUp x ≫ S.nextJ x = 0 := by
  unfold Stage.nextJ
  rw [← Category.assoc, Stage.nextIUp_nextJUnshifted_zero, Limits.zero_comp]

/-- The actual derived inclusion and j short complex is exact. -/
lemma Stage.nextIUp_nextJ_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (ShortComplex.mk (S.nextIUp x) (S.nextJ x) (S.nextIUp_nextJ_zero x)).Exact := by
  have hidx : (x + s) + a = x + (a + s) :=
    (add_right_comm x s a).trans (add_assoc x a s)
  let N₁ : ShortComplex C := ShortComplex.mk (S.nextIUp x) (S.nextJUnshifted x)
    (S.nextIUp_nextJUnshifted_zero x)
  let N₂ : ShortComplex C := ShortComplex.mk (S.nextIUp x) (S.nextJ x)
    (S.nextIUp_nextJ_zero x)
  let φ : N₁ ⟶ N₂ :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (eqToHom (congrArg S.nextE hidx))
      (by simp only [N₁, N₂, Category.id_comp, Category.comp_id])
      (by simp only [N₁, N₂, Stage.nextJ, Category.id_comp, Category.comp_id])
  letI : Epi φ.τ₁ := by
    change Epi (𝟙 _)
    infer_instance
  letI : IsIso φ.τ₂ := by
    change IsIso (𝟙 _)
    infer_instance
  letI : Mono φ.τ₃ := by
    change Mono (eqToHom (congrArg S.nextE hidx))
    infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (S.nextIUp_nextJUnshifted_exact x)

end CategoryTheory.CohomologicalCouple
