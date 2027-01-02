/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.CategoryTheory.Abelian.Injective.FunctorialCokernelResolution
public import Mathlib.Algebra.Homology.Double
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel

/-!
# Cofree nonnegative cochain complexes

The complex `J(X)` has terms `Xⁿ ⊞ Xⁿ⁺¹` and differential `(a,b) ↦ (b,0)`.
A morphism into `J(X)` is determined by one arbitrary map into `Xⁿ` in each
degree. This coordinate description proves injectivity when the coefficients
of `X` are injective, without an infinite-product hypothesis.

The natural augmentation is `(id,d)`. Its cokernel is the signed tail with
terms `Xⁿ⁺¹` and differential `-d`, through an explicit cokernel comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CochainComplex.Cofree

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cofree complex on the underlying graded coefficients. -/
def obj (X : CochainComplex C ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => X.X n ⊞ X.X (n + 1))
    (fun _ => biprod.snd ≫ biprod.inl) (fun _ => by simp [Category.assoc])

@[simp] theorem obj_X (X : CochainComplex C ℕ) (n : ℕ) :
    (obj X).X n = (X.X n ⊞ X.X (n + 1)) := rfl

@[simp] theorem obj_d (X : CochainComplex C ℕ) (n : ℕ) :
    (obj X).d n (n + 1) = biprod.snd ≫ biprod.inl := by
  unfold obj
  exact CochainComplex.of_d (fun k => X.X k ⊞ X.X (k + 1))
    (fun _ => biprod.snd ≫ biprod.inl) n

/-- A family of degreewise first coordinates defines a unique map into the cofree complex. -/
def desc {X Y : CochainComplex C ℕ} (a : ∀ n, X.X n ⟶ Y.X n) : X ⟶ obj Y :=
  CochainComplex.ofHom (X := X) (Y := obj Y)
    (fun n => biprod.lift (a n) (X.d n (n + 1) ≫ a (n + 1))) (fun n => by
      let d := X.d n (n + 1)
      let b := biprod.lift (a n) (d ≫ a (n + 1))
      let b' := biprod.lift (a (n + 1)) (X.d (n + 1) (n + 1 + 1) ≫ a (n + 1 + 1))
      let δ : (Y.X n ⊞ Y.X (n + 1)) ⟶ (Y.X (n + 1) ⊞ Y.X (n + 1 + 1)) :=
        biprod.snd ≫ biprod.inl
      have hδ : (obj Y).d n (n + 1) = δ := obj_d Y n
      have h : b ≫ δ = d ≫ b' := by
        dsimp only [b, b', δ, d]
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.inl_fst, Category.comp_id,
            biprod.lift_snd, biprod.lift_fst]
        · simp only [Category.assoc, biprod.inl_snd, comp_zero, biprod.lift_snd,
            HomologicalComplex.d_comp_d_assoc, zero_comp]
      exact (congrArg (fun f => b ≫ f) hδ).trans h)

@[simp] theorem desc_f {X Y : CochainComplex C ℕ} (a : ∀ n, X.X n ⟶ Y.X n) (n : ℕ) :
    (desc a).f n = biprod.lift (a n) (X.d n (n + 1) ≫ a (n + 1)) := rfl

@[reassoc (attr := simp)]
theorem desc_f_fst {X Y : CochainComplex C ℕ} (a : ∀ n, X.X n ⟶ Y.X n) (n : ℕ) :
    (desc a).f n ≫ biprod.fst = a n :=
  biprod.lift_fst (a n) (X.d n (n + 1) ≫ a (n + 1))

/-- The second coordinate is forced by the cochain-map equation. -/
@[reassoc]
theorem hom_f_snd {X Y : CochainComplex C ℕ} (f : X ⟶ obj Y) (n : ℕ) :
    f.f n ≫ biprod.snd = X.d n (n + 1) ≫ f.f (n + 1) ≫ biprod.fst := by
  let a : X.X n ⟶ (Y.X n ⊞ Y.X (n + 1)) := f.f n
  let b : X.X (n + 1) ⟶ (Y.X (n + 1) ⊞ Y.X (n + 1 + 1)) := f.f (n + 1)
  let δ : (Y.X n ⊞ Y.X (n + 1)) ⟶ (Y.X (n + 1) ⊞ Y.X (n + 1 + 1)) :=
    biprod.snd ≫ biprod.inl
  have hδ : (obj Y).d n (n + 1) = δ := obj_d Y n
  have h : a ≫ δ = X.d n (n + 1) ≫ b :=
    (congrArg (fun g => a ≫ g) hδ).symm.trans (f.comm n (n + 1))
  have hfst := congrArg
    (fun g => g ≫ (biprod.fst : (Y.X (n + 1) ⊞ Y.X (n + 1 + 1)) ⟶ Y.X (n + 1))) h
  change a ≫ biprod.snd = X.d n (n + 1) ≫ b ≫ biprod.fst
  simp only [δ, Category.assoc, biprod.inl_fst, Category.comp_id] at hfst
  exact hfst

theorem hom_ext {X Y : CochainComplex C ℕ} (f g : X ⟶ obj Y)
    (h : ∀ n, f.f n ≫ biprod.fst = g.f n ≫ biprod.fst) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply biprod.hom_ext
  · exact h n
  · exact (hom_f_snd f n).trans
      ((congrArg (fun a => X.d n (n + 1) ≫ a) (h (n + 1))).trans (hom_f_snd g n).symm)

/-- The Hom coordinate universal property of the cofree complex. -/
def homEquiv (X Y : CochainComplex C ℕ) : (X ⟶ obj Y) ≃ (∀ n, X.X n ⟶ Y.X n) where
  toFun f n := f.f n ≫ biprod.fst
  invFun := desc
  left_inv f := by
    apply hom_ext
    intro n
    simp only [desc_f_fst]
  right_inv a := by funext n; exact desc_f_fst a n

@[simp] theorem homEquiv_comp {X Y Z : CochainComplex C ℕ}
    (f : X ⟶ Y) (g : Y ⟶ obj Z) (n : ℕ) :
    homEquiv X Z (f ≫ g) n = f.f n ≫ homEquiv Y Z g n := by
  change (f.f n ≫ g.f n) ≫ biprod.fst = f.f n ≫ (g.f n ≫ biprod.fst)
  exact Category.assoc _ _ _

/-- The cofree action on a cochain map is its diagonal coordinate matrix. -/
def map {X Y : CochainComplex C ℕ} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  CochainComplex.ofHom (X := obj X) (Y := obj Y)
    (fun n => biprod.map (f.f n) (f.f (n + 1))) (fun n => by
      let a := biprod.map (f.f n) (f.f (n + 1))
      let b := biprod.map (f.f (n + 1)) (f.f (n + 1 + 1))
      let dX : (X.X n ⊞ X.X (n + 1)) ⟶ (X.X (n + 1) ⊞ X.X (n + 1 + 1)) :=
        biprod.snd ≫ biprod.inl
      let dY : (Y.X n ⊞ Y.X (n + 1)) ⟶ (Y.X (n + 1) ⊞ Y.X (n + 1 + 1)) :=
        biprod.snd ≫ biprod.inl
      have hx : (obj X).d n (n + 1) = dX := obj_d X n
      have hy : (obj Y).d n (n + 1) = dY := obj_d Y n
      have h : a ≫ dY = dX ≫ b := by
        dsimp only [a, b, dX, dY]
        simp only [Category.assoc, biprod.map_snd_assoc, biprod.inl_map]
      exact (congrArg (fun g => a ≫ g) hy).trans
        (h.trans (congrArg (fun g => g ≫ b) hx).symm))

@[simp] theorem map_f {X Y : CochainComplex C ℕ} (f : X ⟶ Y) (n : ℕ) :
    (map f).f n = biprod.map (f.f n) (f.f (n + 1)) := rfl

/-- The cofree functor on nonnegative cochain complexes. -/
def functor : CochainComplex C ℕ ⥤ CochainComplex C ℕ where
  obj := obj
  map := map
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    change biprod.map (𝟙 (X.X n)) (𝟙 (X.X (n + 1))) = 𝟙 (X.X n ⊞ X.X (n + 1))
    apply biprod.hom_ext <;> simp
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    change biprod.map (f.f n ≫ g.f n) (f.f (n + 1) ≫ g.f (n + 1)) =
      biprod.map (f.f n) (f.f (n + 1)) ≫ biprod.map (g.f n) (g.f (n + 1))
    apply biprod.hom_ext <;> simp [Category.assoc]

instance functor_additive : (functor (C := C)).Additive where
  map_add {_ _ f g} := by
    apply HomologicalComplex.hom_ext
    intro n
    change biprod.map (f.f n + g.f n) (f.f (n + 1) + g.f (n + 1)) =
      biprod.map (f.f n) (f.f (n + 1)) + biprod.map (g.f n) (g.f (n + 1))
    apply biprod.hom_ext <;> simp [Preadditive.comp_add, Preadditive.add_comp]

/-- The injectivity proof extends the arbitrary first coordinates separately. -/
instance obj_injective (Y : CochainComplex C ℕ) [∀ n, Injective (Y.X n)] : Injective (obj Y) where
  factors {X Z} g f _ := by
    have hm (n : ℕ) : Mono (f.f n) :=
      inferInstanceAs (Mono ((HomologicalComplex.eval C (ComplexShape.up ℕ) n).map f))
    let a (n : ℕ) : Z.X n ⟶ Y.X n := by
      letI := hm n
      exact Injective.factorThru (g.f n ≫ biprod.fst) (f.f n)
    refine ⟨desc a, ?_⟩
    apply hom_ext
    intro n
    have ha : f.f n ≫ a n = g.f n ≫ biprod.fst := by
      letI : Mono (f.f n) := hm n
      exact Injective.comp_factorThru (g.f n ≫ biprod.fst) (f.f n)
    change (f.f n ≫ (desc a).f n) ≫ biprod.fst = g.f n ≫ biprod.fst
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun b => f.f n ≫ b) (desc_f_fst a n)).trans ha)

/-- The natural augmentation has coordinates `(id,d)`. -/
def etaObj (X : CochainComplex C ℕ) : X ⟶ obj X := desc (fun n => 𝟙 (X.X n))

@[simp] theorem etaObj_f (X : CochainComplex C ℕ) (n : ℕ) :
    (etaObj X).f n = biprod.lift (𝟙 _) (X.d n (n + 1)) := by
  change biprod.lift (𝟙 (X.X n)) (X.d n (n + 1) ≫ 𝟙 (X.X (n + 1))) =
    biprod.lift (𝟙 (X.X n)) (X.d n (n + 1))
  exact congrArg (biprod.lift (𝟙 (X.X n))) (Category.comp_id (X.d n (n + 1)))

@[reassoc]
theorem etaObj_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    etaObj X ≫ map f = f ≫ etaObj Y := by
  apply hom_ext
  intro n
  let a : X.X n ⟶ (X.X n ⊞ X.X (n + 1)) := (etaObj X).f n
  let b : Y.X n ⟶ (Y.X n ⊞ Y.X (n + 1)) := (etaObj Y).f n
  let d := biprod.map (f.f n) (f.f (n + 1))
  have ha : a ≫ biprod.fst = 𝟙 (X.X n) := desc_f_fst (fun k => 𝟙 (X.X k)) n
  have hb : b ≫ biprod.fst = 𝟙 (Y.X n) := desc_f_fst (fun k => 𝟙 (Y.X k)) n
  have hd : d ≫ biprod.fst = biprod.fst ≫ f.f n := biprod.map_fst (f.f n) (f.f (n + 1))
  change (a ≫ d) ≫ biprod.fst = (f.f n ≫ b) ≫ biprod.fst
  rw [Category.assoc a d, hd, ← Category.assoc a biprod.fst,
    ha, Category.id_comp, Category.assoc (f.f n) b, hb, Category.comp_id]

/-- The augmentation as a natural transformation. -/
def eta : 𝟭 (CochainComplex C ℕ) ⟶ functor where
  app := etaObj
  naturality := fun {_ _} f => (etaObj_naturality f).symm

/-- The signed tail is the explicit cokernel model of the augmentation. -/
def sigmaObj (X : CochainComplex C ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => X.X (n + 1)) (fun n => -X.d (n + 1) (n + 2))
    (fun n => by simp [Preadditive.neg_comp, Preadditive.comp_neg])

@[simp] theorem sigmaObj_X (X : CochainComplex C ℕ) (n : ℕ) :
    (sigmaObj X).X n = X.X (n + 1) := rfl

@[simp] theorem sigmaObj_d (X : CochainComplex C ℕ) (n : ℕ) :
    (sigmaObj X).d n (n + 1) = -X.d (n + 1) (n + 2) := by
  unfold sigmaObj
  exact CochainComplex.of_d (fun k => X.X (k + 1)) (fun k => -X.d (k + 1) (k + 2)) n

def sigmaMap {X Y : CochainComplex C ℕ} (f : X ⟶ Y) : sigmaObj X ⟶ sigmaObj Y :=
  CochainComplex.ofHom (X := sigmaObj X) (Y := sigmaObj Y) (fun n => f.f (n + 1))
    (fun n => by
      let a := f.f (n + 1)
      let b := f.f (n + 2)
      let dX := X.d (n + 1) (n + 2)
      let dY := Y.d (n + 1) (n + 2)
      have hx : (sigmaObj X).d n (n + 1) = -dX := sigmaObj_d X n
      have hy : (sigmaObj Y).d n (n + 1) = -dY := sigmaObj_d Y n
      have h : a ≫ (-dY) = (-dX) ≫ b :=
        (Preadditive.comp_neg a dY).trans
          ((congrArg Neg.neg (f.comm (n + 1) (n + 2))).trans (Preadditive.neg_comp dX b).symm)
      exact (congrArg (fun g => a ≫ g) hy).trans
        (h.trans (congrArg (fun g => g ≫ b) hx).symm))

@[simp] theorem sigmaMap_f {X Y : CochainComplex C ℕ} (f : X ⟶ Y) (n : ℕ) :
    (sigmaMap f).f n = f.f (n + 1) := rfl

def sigmaFunctor : CochainComplex C ℕ ⥤ CochainComplex C ℕ where
  obj := sigmaObj
  map := sigmaMap
  map_id X := HomologicalComplex.hom_ext _ _ (fun _ => rfl)
  map_comp f g := HomologicalComplex.hom_ext _ _ (fun _ => rfl)

instance sigmaFunctor_additive : (sigmaFunctor (C := C)).Additive where
  map_add {_ _ f g} := HomologicalComplex.hom_ext _ _ (fun _ => rfl)

/-- The quotient morphism has coordinates `(-d,id)`. -/
def piObj (X : CochainComplex C ℕ) : obj X ⟶ sigmaObj X :=
  CochainComplex.ofHom (X := obj X) (Y := sigmaObj X)
    (fun n => biprod.desc (-X.d n (n + 1)) (𝟙 (X.X (n + 1)))) (fun n => by
      let d := X.d n (n + 1)
      let d' := X.d (n + 1) (n + 2)
      let a := biprod.desc (-d) (𝟙 (X.X (n + 1)))
      let b := biprod.desc (-d') (𝟙 (X.X (n + 2)))
      let δ : (X.X n ⊞ X.X (n + 1)) ⟶ (X.X (n + 1) ⊞ X.X (n + 2)) :=
        biprod.snd ≫ biprod.inl
      have hδ : (obj X).d n (n + 1) = δ := obj_d X n
      have hσ : (sigmaObj X).d n (n + 1) = -d' := sigmaObj_d X n
      have h : a ≫ (-d') = δ ≫ b := by
        dsimp only [a, b, δ, d, d']
        apply biprod.hom_ext'
        · simp [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg]
        · simp [Category.assoc]
      exact (congrArg (fun g => a ≫ g) hσ).trans
        (h.trans (congrArg (fun g => g ≫ b) hδ).symm))

@[simp] theorem piObj_f (X : CochainComplex C ℕ) (n : ℕ) :
    (piObj X).f n = biprod.desc (-X.d n (n + 1)) (𝟙 _) := rfl

@[reassoc]
theorem piObj_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    map f ≫ piObj Y = piObj X ≫ sigmaMap f := by
  apply HomologicalComplex.hom_ext
  intro n
  change biprod.map (f.f n) (f.f (n + 1)) ≫
      biprod.desc (-Y.d n (n + 1)) (𝟙 (Y.X (n + 1))) =
    biprod.desc (-X.d n (n + 1)) (𝟙 (X.X (n + 1))) ≫ f.f (n + 1)
  apply biprod.hom_ext'
  · simp only [Category.assoc, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
      Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg (f.comm n (n + 1))
  · simp [Category.assoc]

def pi : functor (C := C) ⟶ sigmaFunctor where
  app := piObj
  naturality := fun {_ _} f => piObj_naturality f

@[reassoc (attr := simp)]
theorem etaObj_piObj (X : CochainComplex C ℕ) : etaObj X ≫ piObj X = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  let d := X.d n (n + 1)
  let a := biprod.lift (𝟙 (X.X n)) d
  let b := biprod.desc (-d) (𝟙 (X.X (n + 1)))
  have ha : (etaObj X).f n = a := etaObj_f X n
  have h : a ≫ b = 0 := by
    dsimp only [a, b]
    rw [biprod.lift_desc, Category.id_comp, Category.comp_id, neg_add_cancel]
  change (etaObj X).f n ≫ b = 0
  exact (congrArg (fun g => g ≫ b) ha).trans h

def shortComplex (X : CochainComplex C ℕ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (etaObj X) (piObj X) (etaObj_piObj X)

/-- The presentation splits after evaluation in each degree. -/
def degreeSplitting (X : CochainComplex C ℕ) (n : ℕ) :
    ((shortComplex X).map (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := desc_f_fst (fun k => 𝟙 (X.X k)) n
  s_g := biprod.inr_desc (-X.d n (n + 1)) (𝟙 (X.X (n + 1)))
  id := by
    let L := X.X n
    let R := X.X (n + 1)
    let P := L ⊞ R
    let d : L ⟶ R := X.d n (n + 1)
    let fst : P ⟶ L := biprod.fst
    let snd : P ⟶ R := biprod.snd
    let inl : L ⟶ P := biprod.inl
    let inr : R ⟶ P := biprod.inr
    let a : L ⟶ P := (etaObj X).f n
    let b : P ⟶ R := biprod.desc (-d) (𝟙 R)
    have ha : a = 𝟙 L ≫ inl + d ≫ inr := (etaObj_f X n).trans biprod.lift_eq
    have hb : b = fst ≫ (-d) + snd ≫ 𝟙 R := biprod.desc_eq
    have htotal : fst ≫ inl + snd ≫ inr = 𝟙 P := biprod.total
    change fst ≫ a + b ≫ inr = 𝟙 P
    calc
      fst ≫ a + b ≫ inr = fst ≫ inl + snd ≫ inr := by
        rw [ha, hb, Preadditive.comp_add, Preadditive.add_comp]
        simp only [Category.assoc, Category.id_comp, Category.comp_id,
          Preadditive.neg_comp, Preadditive.comp_neg]
        abel
      _ = 𝟙 P := htotal

theorem shortComplex_shortExact (X : CochainComplex C ℕ) : (shortComplex X).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (degreeSplitting X n).shortExact)

instance etaObj_mono (X : CochainComplex C ℕ) : Mono (etaObj X) :=
  (shortComplex_shortExact X).mono_f

instance piObj_epi (X : CochainComplex C ℕ) : Epi (piObj X) :=
  (shortComplex_shortExact X).epi_g

/-- The canonical comparison from the native cokernel to the signed tail. -/
def sigmaCokernelIso (X : CochainComplex C ℕ) : cokernel (etaObj X) ≅ sigmaObj X := by
  let S := shortComplex X
  have hS : S.ShortExact := shortComplex_shortExact X
  letI : Epi S.g := hS.epi_g
  let q := cokernel.π (etaObj X)
  have hq : S.f ≫ q = 0 := cokernel.condition (etaObj X)
  let a := cokernel.desc (etaObj X) (piObj X) (etaObj_piObj X)
  let b : sigmaObj X ⟶ cokernel (etaObj X) := hS.exact.desc q hq
  have ha : q ≫ a = piObj X := cokernel.π_desc _ _ _
  have hb : piObj X ≫ b = q := hS.exact.g_desc q hq
  refine { hom := a, inv := b, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (cancel_epi q).1
    exact (Category.assoc q a b).symm.trans
      ((congrArg (fun g => g ≫ b) ha).trans (hb.trans (Category.comp_id q).symm))
  · apply (cancel_epi (piObj X)).1
    exact (Category.assoc (piObj X) b a).symm.trans
      ((congrArg (fun g => g ≫ a) hb).trans (ha.trans (Category.comp_id (piObj X)).symm))

@[reassoc (attr := simp)]
theorem cokernel_π_sigmaCokernelIso_hom (X : CochainComplex C ℕ) :
    cokernel.π (etaObj X) ≫ (sigmaCokernelIso X).hom = piObj X :=
  cokernel.π_desc _ _ _

theorem sigmaFunctor_map_shortExact (S : ShortComplex (CochainComplex C ℕ))
    (hS : S.ShortExact) : (S.map (sigmaFunctor (C := C))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change (S.map (HomologicalComplex.eval C (ComplexShape.up ℕ) (n + 1))).ShortExact
  exact hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℕ) (n + 1))

instance sigmaFunctor_preservesHomology : (sigmaFunctor (C := C)).PreservesHomology :=
  (Functor.exact_tfae (sigmaFunctor (C := C))).out 1 3 |>.mp sigmaFunctor_map_shortExact

section InjectiveCoefficients

variable [∀ V : C, Injective V]

/-- Degreewise splittings show that the cofree functor preserves short exact sequences. -/
def mapDegreeSplitting (S : ShortComplex (CochainComplex C ℕ)) (hS : S.ShortExact) (n : ℕ) :
    ((S.map (functor (C := C))).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting := by
  let s := (hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).splittingOfInjective
  let t := (hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℕ) (n + 1))).splittingOfInjective
  let r₀ : S.X₂.X n ⟶ S.X₁.X n := s.r
  let r₁ : S.X₂.X (n + 1) ⟶ S.X₁.X (n + 1) := t.r
  let s₀ : S.X₃.X n ⟶ S.X₂.X n := s.s
  let s₁ : S.X₃.X (n + 1) ⟶ S.X₂.X (n + 1) := t.s
  have hf₀ : S.f.f n ≫ r₀ = 𝟙 (S.X₁.X n) := s.f_r
  have hf₁ : S.f.f (n + 1) ≫ r₁ = 𝟙 (S.X₁.X (n + 1)) := t.f_r
  have hg₀ : s₀ ≫ S.g.f n = 𝟙 (S.X₃.X n) := s.s_g
  have hg₁ : s₁ ≫ S.g.f (n + 1) = 𝟙 (S.X₃.X (n + 1)) := t.s_g
  have hi₀ : r₀ ≫ S.f.f n + S.g.f n ≫ s₀ = 𝟙 (S.X₂.X n) := s.id
  have hi₁ : r₁ ≫ S.f.f (n + 1) + S.g.f (n + 1) ≫ s₁ = 𝟙 (S.X₂.X (n + 1)) := t.id
  refine { r := biprod.map r₀ r₁, s := biprod.map s₀ s₁, f_r := ?_, s_g := ?_, id := ?_ }
  · change biprod.map (S.f.f n) (S.f.f (n + 1)) ≫ biprod.map r₀ r₁ =
      𝟙 (S.X₁.X n ⊞ S.X₁.X (n + 1))
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, hf₀,
        Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, hf₁,
        Category.comp_id, Category.id_comp]
  · change biprod.map s₀ s₁ ≫ biprod.map (S.g.f n) (S.g.f (n + 1)) =
      𝟙 (S.X₃.X n ⊞ S.X₃.X (n + 1))
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, hg₀,
        Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, hg₁,
        Category.comp_id, Category.id_comp]
  · change biprod.map r₀ r₁ ≫ biprod.map (S.f.f n) (S.f.f (n + 1)) +
        biprod.map (S.g.f n) (S.g.f (n + 1)) ≫ biprod.map s₀ s₁ =
      𝟙 (S.X₂.X n ⊞ S.X₂.X (n + 1))
    apply biprod.hom_ext
    · simp only [Preadditive.add_comp, Category.assoc, biprod.map_fst, biprod.map_fst_assoc,
        ← Preadditive.comp_add, hi₀, Category.comp_id, Category.id_comp]
    · simp only [Preadditive.add_comp, Category.assoc, biprod.map_snd, biprod.map_snd_assoc,
        ← Preadditive.comp_add, hi₁, Category.comp_id, Category.id_comp]

theorem functor_map_shortExact (S : ShortComplex (CochainComplex C ℕ)) (hS : S.ShortExact) :
    (S.map (functor (C := C))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (mapDegreeSplitting S hS n).shortExact)

instance functor_preservesHomology : (functor (C := C)).PreservesHomology :=
  (Functor.exact_tfae (functor (C := C))).out 1 3 |>.mp functor_map_shortExact

/-- The concrete cofree presentation supplies the general functorial resolution interface. -/
def stepModel : CategoryTheory.FunctorialInjectiveStep (CochainComplex C ℕ) where
  cofree := functor
  sigma := sigmaFunctor
  cofreeAdditive := inferInstance
  sigmaAdditive := inferInstance
  cofreePreservesHomology := inferInstance
  sigmaPreservesHomology := inferInstance
  eta := eta
  pi := pi
  zero := etaObj_piObj
  shortExact X := by
    change (shortComplex X).ShortExact
    exact shortComplex_shortExact X
  injective X := by
    change Injective (obj X)
    exact @obj_injective C _ _ X (fun n => ‹∀ V : C, Injective V› (X.X n))

instance enoughInjectives : EnoughInjectives (CochainComplex C ℕ) :=
  (stepModel (C := C)).enoughInjectives

/-- The actual injective resolution of a nonnegative cochain complex. -/
def injectiveResolution (X : CochainComplex C ℕ) : InjectiveResolution X :=
  (stepModel (C := C)).injectiveResolution X

end InjectiveCoefficients
end CochainComplex.Cofree
