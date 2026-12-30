/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import MathlibExt.Algebra.Homology.HomotopyCofiberQuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Tactic

/-!
# The kernel model of a native cochain homotopy fibre

For a short exact sequence, the first complex maps to the shifted cone of
the second map. The construction uses the native cone rotation and the
native short-exact cone comparison. The first projection is the original
inclusion and the second projection is zero. Its quasi-isomorphism is earned
from the same short exact sequence, and strict sequence maps preserve it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

universe u v

namespace CochainComplex.ShortExactHomotopyFiber

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native shifted cone of an actual second map. -/
def fibre {K L : CochainComplex C ℤ} (g : K ⟶ L) : CochainComplex C ℤ :=
  (CochainComplex.shiftFunctor C (-1 : ℤ)).obj (mappingCone g)

private theorem coneMap_first {F G F' G' : CochainComplex C ℤ}
    (f : F ⟶ G) (g : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
    (h : f ≫ b = a ≫ g) (i j : ℤ) (hij : i + 1 = j) :
    (mappingCone.map f g a b h).f i ≫ (mappingCone.fst g).1.v i j hij =
      (mappingCone.fst f).1.v i j hij ≫ a.f j := by
  simp [mappingCone.map, mappingCone.desc_f _ _ _ _ i j hij, Category.assoc]

private theorem coneMap_second {F G F' G' : CochainComplex C ℤ}
    (f : F ⟶ G) (g : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
    (h : f ≫ b = a ≫ g) (i : ℤ) :
    (mappingCone.map f g a b h).f i ≫ (mappingCone.snd g).v i i (add_zero i) =
      (mappingCone.snd f).v i i (add_zero i) ≫ b.f i := by
  simp [mappingCone.map, mappingCone.desc_f _ _ _ _ i (i + 1) rfl, Category.assoc]

variable (S : ShortComplex (CochainComplex C ℤ))

/-- The actual cone map induced by the native short-exact descent. -/
def descentConeMap : mappingCone (mappingCone.inr S.f) ⟶ mappingCone S.g :=
  mappingCone.map (mappingCone.inr S.f) S.g (𝟙 S.X₂)
    (mappingCone.descShortComplex S)
    (by rw [mappingCone.inr_descShortComplex, Category.id_comp])

/-- Native rotation followed by descent, with its sign chosen so that the
first projection is the original inclusion. -/
def suspendedComparison : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g :=
  (mappingCone.rotateHomotopyEquiv S.f).hom ≫ descentConeMap S

/-- The first complex maps to the actual homotopy fibre of the second map. -/
def comparison : S.X₁ ⟶ fibre (C := C) S.g :=
  (CategoryTheory.shiftFunctorCompIsoId (CochainComplex C ℤ) (1 : ℤ) (-1)
    (by omega)).inv.app S.X₁ ≫
    (CochainComplex.shiftFunctor C (-1 : ℤ)).map (suspendedComparison S)

/-- The native first projection of the homotopy fibre. -/
def first (n : ℤ) : (fibre (C := C) S.g).X n ⟶ S.X₂.X n :=
  (mappingCone.fst S.g).1.v (n - 1) n (by omega)

/-- The native second projection retains the preceding degree. -/
def second (n : ℤ) : (fibre (C := C) S.g).X n ⟶ S.X₃.X (n - 1) :=
  (mappingCone.snd S.g).v (n - 1) (n - 1) (add_zero _)

private theorem suspendedComparison_first (n : ℤ) :
    (suspendedComparison S).f n ≫ (mappingCone.fst S.g).1.v n (n + 1) rfl =
      S.f.f (n + 1) := by
  let r := (mappingCone.rotateHomotopyEquiv S.f).hom
  let d := descentConeMap S
  let p := (mappingCone.fst S.g).1.v n (n + 1) rfl
  let q := (mappingCone.fst (mappingCone.inr S.f)).1.v n (n + 1) rfl
  have hcomm : mappingCone.inr S.f ≫ mappingCone.descShortComplex S = 𝟙 S.X₂ ≫ S.g :=
    (mappingCone.inr_descShortComplex S).trans (Category.id_comp S.g).symm
  have hd : d.f n ≫ p = q := by
    have h := coneMap_first (mappingCone.inr S.f) S.g (𝟙 S.X₂)
      (mappingCone.descShortComplex S) hcomm n (n + 1) rfl
    exact h.trans ((congrArg (fun m => q ≫ m) (HomologicalComplex.id_f S.X₂ (n + 1))).trans
      (Category.comp_id q))
  have hsign : (1 * 1 + ((1 * (1 - 1)) / 2) : ℤ).negOnePow = (-1 : ℤˣ) := by decide
  have hshift : ((Cochain.ofHom S.f).leftShift 1 1 (zero_add 1)).v n (n + 1) rfl =
      -S.f.f (n + 1) := by
    calc
      _ = -(𝟙 (S.X₁.X (n + 1)) ≫ S.f.f (n + 1)) := by
        simpa only [hsign, Cochain.ofHom_v, CochainComplex.shiftFunctorObjXIso,
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Units.neg_smul, one_smul]
          using (Cochain.ofHom S.f).leftShift_v 1 1 (zero_add 1) n (n + 1) rfl (n + 1)
            (add_zero (n + 1))
      _ = _ := congrArg (fun f : S.X₁.X (n + 1) ⟶ S.X₂.X (n + 1) => -f)
        (Category.id_comp (S.f.f (n + 1)))
  have hr : r.f n ≫ q = S.f.f (n + 1) := by
    simp only [r, q, mappingCone.rotateHomotopyEquiv, mappingCone.lift_f_fst_v,
      Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe, Cochain.neg_v, hshift, neg_neg]
  calc
    _ = (r.f n ≫ d.f n) ≫ p :=
      congrArg (fun m => m ≫ p) (HomologicalComplex.comp_f r d n)
    _ = r.f n ≫ (d.f n ≫ p) := Category.assoc _ _ _
    _ = r.f n ≫ q := congrArg (fun m => r.f n ≫ m) hd
    _ = _ := hr

private theorem suspendedComparison_second (n : ℤ) :
    (suspendedComparison S).f n ≫
      (mappingCone.snd S.g).v n n (add_zero _) = 0 := by
  let r := (mappingCone.rotateHomotopyEquiv S.f).hom
  let d := descentConeMap S
  let p := (mappingCone.snd S.g).v n n (add_zero n)
  let q := (mappingCone.snd (mappingCone.inr S.f)).v n n (add_zero n)
  let b := mappingCone.descShortComplex S
  let u := (mappingCone.inl S.f).v (n + 1) n (by omega)
  have hcomm : mappingCone.inr S.f ≫ mappingCone.descShortComplex S = 𝟙 S.X₂ ≫ S.g :=
    (mappingCone.inr_descShortComplex S).trans (Category.id_comp S.g).symm
  have hd : d.f n ≫ p = q ≫ b.f n :=
    coneMap_second (mappingCone.inr S.f) S.g (𝟙 S.X₂) b hcomm n
  have hsign : (1 * 0 + ((1 * (1 - 1)) / 2) : ℤ).negOnePow = (1 : ℤˣ) := by decide
  have hshift : ((mappingCone.inl S.f).leftShift 1 0 (neg_add_cancel 1)).v
      n n (add_zero n) = u := by
    calc
      _ = 𝟙 (S.X₁.X (n + 1)) ≫ u := by
        simpa only [u, hsign, CochainComplex.shiftFunctorObjXIso,
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, one_smul]
          using (mappingCone.inl S.f).leftShift_v 1 0 (neg_add_cancel 1) n n
            (add_zero n) (n + 1) (by omega)
      _ = _ := Category.id_comp u
  have hr : r.f n ≫ q = -u := by
    simp only [r, q, mappingCone.rotateHomotopyEquiv, mappingCone.lift_f_snd_v,
      Cochain.neg_v, hshift]
  have hu : u ≫ b.f n = 0 := mappingCone.inl_v_descShortComplex_f S (n + 1) n (by omega)
  calc
    _ = (r.f n ≫ d.f n) ≫ p :=
      congrArg (fun m => m ≫ p) (HomologicalComplex.comp_f r d n)
    _ = r.f n ≫ (d.f n ≫ p) := Category.assoc _ _ _
    _ = r.f n ≫ (q ≫ b.f n) := congrArg (fun m => r.f n ≫ m) hd
    _ = (r.f n ≫ q) ≫ b.f n := (Category.assoc _ _ _).symm
    _ = (-u) ≫ b.f n := congrArg (fun m => m ≫ b.f n) hr
    _ = 0 := by rw [Preadditive.neg_comp, hu, neg_zero]

private theorem comparison_f (n : ℤ) :
    (comparison S).f n =
      (S.X₁.XIsoOfEq (show n = n - 1 + 1 by omega)).hom ≫
        (suspendedComparison S).f (n - 1) := by
  let K : CochainComplex C ℤ := S.X₁
  let F : CochainComplex C ℤ ⥤ CochainComplex C ℤ := CochainComplex.shiftFunctor C (-1)
  let h : (1 : ℤ) + (-1) = 0 := by decide
  let cancel : K ⟶ F.obj (K⟦(1 : ℤ)⟧) :=
    (CategoryTheory.shiftFunctorCompIsoId (CochainComplex C ℤ) 1 (-1) h).inv.app K
  let z : K ⟶ (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (0 : ℤ)).obj K :=
    (CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app K
  let a : (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (0 : ℤ)).obj K ⟶
      F.obj (K⟦(1 : ℤ)⟧) :=
    (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) 1 (-1) 0 h).hom.app K
  let h₀ : n = n + 0 := (add_zero n).symm
  let h₁ : n + 0 = n - 1 + 1 := by omega
  let h₂ : n = n - 1 + 1 := by omega
  have hz : z.f n = (K.XIsoOfEq h₀).hom :=
    CochainComplex.shiftFunctorZero_inv_app_f K n
  have ha : a.f n = (K.XIsoOfEq h₁).hom :=
    CochainComplex.shiftFunctorAdd'_hom_app_f' K 1 (-1) 0 h n
  have hcancel : cancel.f n = (K.XIsoOfEq h₂).hom := by
    calc
      _ = z.f n ≫ a.f n := HomologicalComplex.comp_f z a n
      _ = (K.XIsoOfEq h₀).hom ≫ a.f n := congrArg (fun m => m ≫ a.f n) hz
      _ = (K.XIsoOfEq h₀).hom ≫ (K.XIsoOfEq h₁).hom :=
        congrArg (fun m => (K.XIsoOfEq h₀).hom ≫ m) ha
      _ = _ := HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom K h₀ h₁
  have hshift : (F.map (suspendedComparison S)).f n = (suspendedComparison S).f (n - 1) :=
    CochainComplex.shiftFunctor_map_f' (suspendedComparison S) (-1) n
  calc
    _ = cancel.f n ≫ (F.map (suspendedComparison S)).f n :=
      HomologicalComplex.comp_f cancel (F.map (suspendedComparison S)) n
    _ = (K.XIsoOfEq h₂).hom ≫ (F.map (suspendedComparison S)).f n :=
      congrArg (fun m => m ≫ (F.map (suspendedComparison S)).f n) hcancel
    _ = _ := congrArg (fun m => (K.XIsoOfEq h₂).hom ≫ m) hshift

/-- The actual comparison retains the original inclusion in every degree. -/
@[reassoc (attr := simp)]
theorem comparison_first (n : ℤ) :
    (comparison S).f n ≫ first S n = S.f.f n := by
  have h (i j : ℤ) (hij : i + 1 = j) :
      ((S.X₁.XIsoOfEq hij.symm).hom ≫ (suspendedComparison S).f i) ≫
        (mappingCone.fst S.g).1.v i j hij = S.f.f j := by
    subst j
    simpa only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp] using
      suspendedComparison_first S i
  let hi : n - 1 + 1 = n := by omega
  calc
    _ = ((S.X₁.XIsoOfEq hi.symm).hom ≫ (suspendedComparison S).f (n - 1)) ≫ first S n :=
      congrArg (fun m => m ≫ first S n) (comparison_f S n)
    _ = _ := h (n - 1) n hi

/-- The same actual comparison has zero second coordinate. -/
@[reassoc (attr := simp)]
theorem comparison_second (n : ℤ) :
    (comparison S).f n ≫ second S n = 0 := by
  let e := (S.X₁.XIsoOfEq (show n = n - 1 + 1 by omega)).hom
  have h : (suspendedComparison S).f (n - 1) ≫ second S n = 0 :=
    suspendedComparison_second S (n - 1)
  calc
    _ = (e ≫ (suspendedComparison S).f (n - 1)) ≫ second S n :=
      congrArg (fun m => m ≫ second S n) (comparison_f S n)
    _ = e ≫ ((suspendedComparison S).f (n - 1) ≫ second S n) := Category.assoc _ _ _
    _ = e ≫ 0 := congrArg (fun m => e ≫ m) h
    _ = 0 := by simp only [comp_zero]

/-- The comparison is a quasi-isomorphism from the actual short exact input. -/
theorem comparison_quasiIso (hS : S.ShortExact) : QuasiIso (comparison S) := by
  let _ : QuasiIso (mappingCone.descShortComplex S) :=
    mappingCone.quasiIso_descShortComplex hS
  let _ : QuasiIso (descentConeMap S) := mappingCone.quasiIso_map
    (mappingCone.inr S.f) S.g (𝟙 S.X₂) (mappingCone.descShortComplex S)
    (by rw [mappingCone.inr_descShortComplex, Category.id_comp]) inferInstance inferInstance
  let r := mappingCone.rotateHomotopyEquiv S.f
  let _ : QuasiIso r.hom := r.quasiIso_hom
  have hs : QuasiIso (suspendedComparison S) := quasiIso_comp r.hom (descentConeMap S)
  let F : CochainComplex C ℤ ⥤ CochainComplex C ℤ := CochainComplex.shiftFunctor C (-1)
  let e := CategoryTheory.shiftFunctorCompIsoId (CochainComplex C ℤ) (1 : ℤ) (-1) (by omega)
  let cancel : S.X₁ ⟶ F.obj (S.X₁⟦(1 : ℤ)⟧) := e.inv.app S.X₁
  let _ : QuasiIso cancel := by
    change QuasiIso (e.inv.app S.X₁)
    infer_instance
  let _ : QuasiIso (F.map (suspendedComparison S)) :=
    (CochainComplex.quasiIso_shift_iff (suspendedComparison S) (-1 : ℤ)).2 hs
  change QuasiIso (cancel ≫ F.map (suspendedComparison S))
  exact quasiIso_comp cancel (F.map (suspendedComparison S))

variable {S} {T : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ T)

/-- The actual fibre map of a strict short-complex morphism. -/
def map : fibre (C := C) S.g ⟶ fibre (C := C) T.g :=
  (CochainComplex.shiftFunctor C (-1 : ℤ)).map (mappingCone.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)

/-- The actual fibre map preserves the first original sequence component. -/
@[reassoc]
theorem map_first (n : ℤ) :
    (map φ).f n ≫ first T n = first S n ≫ φ.τ₂.f n := by
  let m : mappingCone S.g ⟶ mappingCone T.g :=
    mappingCone.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  have hs : (map φ).f n = m.f (n - 1) := CochainComplex.shiftFunctor_map_f' m (-1) n
  calc
    _ = m.f (n - 1) ≫ first T n := congrArg (fun f => f ≫ first T n) hs
    _ = _ := coneMap_first S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm (n - 1) n (by omega)

/-- Its second component is the third sequence map in the preceding degree. -/
@[reassoc]
theorem map_second (n : ℤ) :
    (map φ).f n ≫ second T n = second S n ≫ φ.τ₃.f (n - 1) := by
  let m : mappingCone S.g ⟶ mappingCone T.g :=
    mappingCone.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  have hs : (map φ).f n = m.f (n - 1) := CochainComplex.shiftFunctor_map_f' m (-1) n
  calc
    _ = m.f (n - 1) ≫ second T n := congrArg (fun f => f ≫ second T n) hs
    _ = _ := coneMap_second S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm (n - 1)

/-- Strict sequence maps preserve the actual comparison in the first leg. -/
@[reassoc]
theorem comparison_naturality :
    comparison S ≫ map φ = φ.τ₁ ≫ comparison T := by
  apply HomologicalComplex.hom_ext
  intro n
  have hl := HomologicalComplex.comp_f (comparison S) (map φ) n
  have hr := HomologicalComplex.comp_f φ.τ₁ (comparison T) n
  apply (mappingCone.ext_to_iff T.g (n - 1) n (by omega) _ _).2
  constructor
  · change (comparison S ≫ map φ).f n ≫ first T n = (φ.τ₁ ≫ comparison T).f n ≫ first T n
    have hcomm : S.f.f n ≫ φ.τ₂.f n = φ.τ₁.f n ≫ T.f.f n :=
      (HomologicalComplex.comp_f S.f φ.τ₂ n).symm.trans
        ((congrArg (fun f : S.X₁ ⟶ T.X₂ => f.f n) φ.comm₁₂.symm).trans
          (HomologicalComplex.comp_f φ.τ₁ T.f n))
    calc
      _ = ((comparison S).f n ≫ (map φ).f n) ≫ first T n :=
        congrArg (fun f => f ≫ first T n) hl
      _ = (comparison S).f n ≫ ((map φ).f n ≫ first T n) := Category.assoc _ _ _
      _ = (comparison S).f n ≫ (first S n ≫ φ.τ₂.f n) :=
        congrArg (fun f => (comparison S).f n ≫ f) (map_first φ n)
      _ = ((comparison S).f n ≫ first S n) ≫ φ.τ₂.f n := (Category.assoc _ _ _).symm
      _ = S.f.f n ≫ φ.τ₂.f n := congrArg (fun f => f ≫ φ.τ₂.f n) (comparison_first S n)
      _ = φ.τ₁.f n ≫ T.f.f n := hcomm
      _ = φ.τ₁.f n ≫ ((comparison T).f n ≫ first T n) :=
        congrArg (fun f => φ.τ₁.f n ≫ f) (comparison_first T n).symm
      _ = (φ.τ₁.f n ≫ (comparison T).f n) ≫ first T n := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun f => f ≫ first T n) hr.symm
  · change (comparison S ≫ map φ).f n ≫ second T n = (φ.τ₁ ≫ comparison T).f n ≫ second T n
    calc
      _ = ((comparison S).f n ≫ (map φ).f n) ≫ second T n :=
        congrArg (fun f => f ≫ second T n) hl
      _ = (comparison S).f n ≫ ((map φ).f n ≫ second T n) := Category.assoc _ _ _
      _ = (comparison S).f n ≫ (second S n ≫ φ.τ₃.f (n - 1)) :=
        congrArg (fun f => (comparison S).f n ≫ f) (map_second φ n)
      _ = ((comparison S).f n ≫ second S n) ≫ φ.τ₃.f (n - 1) :=
        (Category.assoc _ _ _).symm
      _ = 0 := by rw [comparison_second, zero_comp]
      _ = φ.τ₁.f n ≫ ((comparison T).f n ≫ second T n) := by
        rw [comparison_second, comp_zero]
      _ = (φ.τ₁.f n ≫ (comparison T).f n) ≫ second T n := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun f => f ≫ second T n) hr.symm

end CochainComplex.ShortExactHomotopyFiber
