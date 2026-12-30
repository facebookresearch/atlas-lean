/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleSuccessorPage

/-!
# Exactness of the actual derived j and k maps

Two finite pullback covers lift a kernel witness first to page cycles and
then through the original j/k exact row. The resulting factorization through
the derived j map proves that its incoming-to-cycles map is epic. The final
index equality is transported by isomorphisms of the actual short complexes.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

private lemma Stage.nextJUnshifted_nextK_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (ShortComplex.mk (S.nextJUnshifted x) (S.nextK ((x + s) + a))
      (S.nextJUnshifted_nextK_zero x)).Exact := by
  let u := (x + s) + a
  let N : ShortComplex C :=
    ShortComplex.mk (S.nextJUnshifted x) (S.nextK u) (S.nextJUnshifted_nextK_zero x)
  let H := S.page.sc u
  let O : ShortComplex C := ShortComplex.mk (S.j (x + s)) (S.k u) (S.j_k (x + s))
  let π : H.cycles ⟶ N.X₂ := H.homologyπ
  let c : H.cycles ⟶ O.X₂ := S.page.iCycles u
  let i : N.X₃ ⟶ O.X₃ := (S.row u).iCycles
  letI : Epi π := by
    change Epi H.homologyπ
    infer_instance
  let P₁ := pullback N.iCycles π
  let e₁ : P₁ ⟶ N.cycles := pullback.fst N.iCycles π
  let v₁ : P₁ ⟶ H.cycles := pullback.snd N.iCycles π
  letI : Epi e₁ := Abelian.epi_pullback_of_epi_g N.iCycles π
  have h₁ : v₁ ≫ π = e₁ ≫ N.iCycles :=
    (pullback.condition (f := N.iCycles) (g := π)).symm
  have hNg : N.iCycles ≫ N.g = 0 := N.iCycles_g
  have hNi : N.iCycles ≫ N.g ≫ i = 0 :=
    Eq.trans (Category.assoc N.iCycles N.g i).symm
      (Eq.trans (congrArg (fun f => f ≫ i) hNg) Limits.zero_comp)
  have hCoverK : (v₁ ≫ π) ≫ N.g ≫ i = 0 :=
    Eq.trans (congrArg (fun f => f ≫ N.g ≫ i) h₁)
      (Eq.trans (Category.assoc e₁ N.iCycles (N.g ≫ i))
        (Eq.trans (congrArg (fun f => e₁ ≫ f) hNi) Limits.comp_zero))
  have hK : π ≫ N.g ≫ i = c ≫ O.g := S.nextK_characteristic u
  have hk₀ : (v₁ ≫ c) ≫ O.g = 0 :=
    Eq.trans (Category.assoc v₁ c O.g)
      (Eq.trans (congrArg (fun f => v₁ ≫ f) hK.symm)
        (Eq.trans (Category.assoc v₁ π (N.g ≫ i)).symm hCoverK))
  have hO : O.Exact := S.exact_j_k (x + s)
  letI : Epi O.toCycles := hO.epi_toCycles
  let w : P₁ ⟶ O.cycles := O.liftCycles (v₁ ≫ c) hk₀
  let P₂ := pullback w O.toCycles
  let e₂ : P₂ ⟶ P₁ := pullback.fst w O.toCycles
  let v₂ : P₂ ⟶ O.X₁ := pullback.snd w O.toCycles
  letI : Epi e₂ := Abelian.epi_pullback_of_epi_g w O.toCycles
  have hp : e₂ ≫ w = v₂ ≫ O.toCycles := pullback.condition (f := w) (g := O.toCycles)
  have hw : w ≫ O.iCycles = v₁ ≫ c := O.liftCycles_i (v₁ ≫ c) hk₀
  have h₂a : v₂ ≫ O.f = (e₂ ≫ w) ≫ O.iCycles :=
    Eq.trans (congrArg (fun f => v₂ ≫ f) O.toCycles_i.symm)
      (Eq.trans (Category.assoc v₂ O.toCycles O.iCycles).symm
        (congrArg (fun f => f ≫ O.iCycles) hp.symm))
  have h₂ : v₂ ≫ O.f = (e₂ ≫ v₁) ≫ c :=
    Eq.trans h₂a (Eq.trans (Category.assoc e₂ w O.iCycles)
      (Eq.trans (congrArg (fun f => e₂ ≫ f) hw) (Category.assoc e₂ v₁ c).symm))
  let z := (ComplexShape.up' a).next u
  let j : O.X₁ ⟶ S.page.X u := O.f
  have hj : j ≫ S.page.d u z = 0 :=
    HomologicalComplex.ofSquareZeroFactorizations_j_comp_d a S.E S.D S.k S.j S.j_k (x + s) z
  let l : O.X₁ ⟶ H.cycles := S.page.liftCycles j z rfl hj
  have hl : l ≫ c = O.f := S.page.liftCycles_i j z rfl hj
  have hcycles : v₂ ≫ l = e₂ ≫ v₁ :=
    (cancel_mono (S.page.iCycles u)).1
      (Eq.trans (Category.assoc v₂ l c) (Eq.trans (congrArg (fun f => v₂ ≫ f) hl) h₂))
  let t : O.X₁ ⟶ N.X₁ := (S.row x).toCycles
  let m : P₂ ⟶ N.X₁ := v₂ ≫ t
  let e : P₂ ⟶ N.cycles := e₂ ≫ e₁
  letI : Epi e := epi_comp' (inferInstance : Epi e₂) (inferInstance : Epi e₁)
  have hJ : t ≫ N.f = l ≫ π := S.toCycles_nextJUnshifted x
  have hCoverJ : v₂ ≫ (l ≫ π) = e ≫ N.iCycles :=
    Eq.trans (Category.assoc v₂ l π).symm
      (Eq.trans (congrArg (fun f => f ≫ π) hcycles)
        (Eq.trans (Category.assoc e₂ v₁ π)
          (Eq.trans (congrArg (fun f => e₂ ≫ f) h₁) (Category.assoc e₂ e₁ N.iCycles).symm)))
  have hm : m ≫ N.f = e ≫ N.iCycles :=
    Eq.trans (Category.assoc v₂ t N.f) (Eq.trans (congrArg (fun f => v₂ ≫ f) hJ) hCoverJ)
  have hmf : m ≫ N.toCycles = e :=
    (cancel_mono N.iCycles).1
      (Eq.trans (Category.assoc m N.toCycles N.iCycles)
        (Eq.trans (congrArg (fun f => m ≫ f) N.toCycles_i) hm))
  have ht : Epi N.toCycles := epi_of_epi_fac hmf
  exact (ShortComplex.exact_iff_epi_toCycles (S := N)).mpr ht

private lemma transportFamilyMap {κ : Type*} {E D : κ → C}
    (f : ∀ x, E x ⟶ D x) {x y : κ} (h : x = y) :
    eqToHom (congrArg E h) ≫ f y = f x ≫ eqToHom (congrArg D h) := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The actual derived j and k short complex is exact. -/
lemma Stage.nextJ_nextK_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    (ShortComplex.mk (S.nextJ x) (S.nextK (x + (a + s)))
      (S.nextJ_nextK_zero x)).Exact := by
  let u := (x + s) + a
  let v := x + (a + s)
  have hidx : u = v := (add_right_comm x s a).trans (add_assoc x a s)
  have hmap : eqToHom (congrArg S.nextE hidx) ≫ S.nextK v =
      S.nextK u ≫ eqToHom (congrArg S.nextD hidx) :=
    transportFamilyMap S.nextK hidx
  let N₁ : ShortComplex C :=
    ShortComplex.mk (S.nextJUnshifted x) (S.nextK u) (S.nextJUnshifted_nextK_zero x)
  let N₂ : ShortComplex C :=
    ShortComplex.mk (S.nextJ x) (S.nextK v) (S.nextJ_nextK_zero x)
  let φ : N₁ ⟶ N₂ :=
    ShortComplex.homMk (𝟙 _) (eqToHom (congrArg S.nextE hidx))
      (eqToHom (congrArg S.nextD hidx))
      (by simp only [N₁, N₂, Stage.nextJ, Category.id_comp, Category.comp_id])
      (by simp only [N₁, N₂, ← hmap])
  letI : Epi φ.τ₁ := by
    change Epi (𝟙 _)
    infer_instance
  letI : IsIso φ.τ₂ := by
    change IsIso (eqToHom (congrArg S.nextE hidx))
    infer_instance
  letI : Mono φ.τ₃ := by
    change Mono (eqToHom (congrArg S.nextD hidx))
    infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (S.nextJUnshifted_nextK_exact x)

end CategoryTheory.CohomologicalCouple
