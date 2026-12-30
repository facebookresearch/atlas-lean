/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.NonnegativeCofree
public import Mathlib.CategoryTheory.Adjunction.Limits
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel
public meta import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.Omega

/-!
# Cycles in a cofree injective resolution

The degree-zero cycles functor is right adjoint to the degree-zero single
complex. On the cofree complex its cycles are the first coordinate.
Applying it to the functorial cofree resolution gives the original complex,
with the degreewise comparison sign `(-1)^(r*(r+1)/2)`. The right-derived
cycles functors are therefore the ordinary cohomology objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CochainComplex.Cofree

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual degree-zero cycles functor. -/
def cyclesZeroFunctor : CochainComplex C ℕ ⥤ C :=
  HomologicalComplex.cyclesFunctor C (ComplexShape.up ℕ) 0

@[simp] theorem cyclesZeroFunctor_obj (X : CochainComplex C ℕ) :
    (cyclesZeroFunctor (C := C)).obj X = X.cycles 0 := rfl

@[simp] theorem cyclesZeroFunctor_map {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    (cyclesZeroFunctor (C := C)).map f = cyclesMap f 0 := rfl

instance cyclesZeroFunctor_additive : (cyclesZeroFunctor (C := C)).Additive where
  map_add {X Y} f g := by
    change cyclesMap (f + g) 0 = cyclesMap f 0 + cyclesMap g 0
    apply (cancel_mono (Y.iCycles 0)).1
    simp [Preadditive.add_comp, Preadditive.comp_add]

/-- The single-complex Hom equivalence is expressed through the actual cycle kernel. -/
def singleCyclesHomEquiv (V : C) (X : CochainComplex C ℕ) :
    ((CochainComplex.single₀ C).obj V ⟶ X) ≃ (V ⟶ X.cycles 0) :=
  (CochainComplex.fromSingle₀Equiv X V).trans
    { toFun f := X.liftCycles (i := 0) f.1 1 (by simp) f.2
      invFun g := ⟨g ≫ X.iCycles 0, by simp⟩
      left_inv f := Subtype.ext (X.liftCycles_i f.1 1 _ _)
      right_inv g := (cancel_mono (X.iCycles 0)).1 (X.liftCycles_i (g ≫ X.iCycles 0) 1 _ _) }

private theorem singleCyclesHomEquiv_symm_f_zero (V : C) (X : CochainComplex C ℕ)
    (g : V ⟶ X.cycles 0) :
    ((singleCyclesHomEquiv V X).symm g).f 0 = g ≫ X.iCycles 0 :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem singleCyclesHomEquiv_comp_iCycles (V : C) (X : CochainComplex C ℕ)
    (f : (CochainComplex.single₀ C).obj V ⟶ X) :
    singleCyclesHomEquiv V X f ≫ X.iCycles 0 = f.f 0 :=
  let a := CochainComplex.fromSingle₀Equiv X V f
  X.liftCycles_i (i := (0 : ℕ)) a.1 1 (by simp) a.2

/-- Degree-zero cycles are the right adjoint of the degree-zero single functor. -/
def cyclesZeroAdjunction : CochainComplex.single₀ C ⊣ cyclesZeroFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := singleCyclesHomEquiv
      homEquiv_naturality_left_symm := by
        intro V W X f g
        let i := X.iCycles 0
        let a := ((singleCyclesHomEquiv W X).symm g).f 0
        let s := ((CochainComplex.single₀ C).map f).f 0
        have ha : a = g ≫ i := singleCyclesHomEquiv_symm_f_zero W X g
        have hs : s = f := CochainComplex.single₀_map_f_zero f
        apply HomologicalComplex.from_single_hom_ext (j := (0 : ℕ))
        change ((singleCyclesHomEquiv V X).symm (f ≫ g)).f 0 = s ≫ a
        exact (singleCyclesHomEquiv_symm_f_zero V X (f ≫ g)).trans
          ((Category.assoc f g i).trans (congrArg₂ (fun u v => u ≫ v) hs ha).symm)
      homEquiv_naturality_right := by
        intro V X Y f g
        let a := singleCyclesHomEquiv V X f
        let b := singleCyclesHomEquiv V Y (f ≫ g)
        let m := cyclesMap g 0
        let i := X.iCycles 0
        let j := Y.iCycles 0
        let f₀ : V ⟶ X.X 0 := f.f 0
        let g₀ := g.f 0
        have ha : a ≫ i = f₀ := singleCyclesHomEquiv_comp_iCycles V X f
        have hb : b ≫ j = f₀ ≫ g₀ := singleCyclesHomEquiv_comp_iCycles V Y (f ≫ g)
        have hm : m ≫ j = i ≫ g₀ := cyclesMap_i g 0
        apply (cancel_mono j).1
        change b ≫ j = (a ≫ m) ≫ j
        have h : (a ≫ m) ≫ j = f₀ ≫ g₀ :=
          (Category.assoc a m j).trans ((congrArg (fun u => a ≫ u) hm).trans
            ((Category.assoc a i g₀).symm.trans (congrArg (fun u => u ≫ g₀) ha)))
        exact hb.trans h.symm }

instance cyclesZeroFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (cyclesZeroFunctor (C := C)) := by
  letI : PreservesLimitsOfSize.{0, 0} (cyclesZeroFunctor (C := C)) :=
    (cyclesZeroAdjunction (C := C)).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits _

theorem cofree_iCycles_snd (X : CochainComplex C ℕ) :
    (obj X).iCycles 0 ≫ biprod.snd = 0 := by
  let i : (obj X).cycles 0 ⟶ (X.X 0 ⊞ X.X 1) := (obj X).iCycles 0
  let p : (X.X 0 ⊞ X.X 1) ⟶ X.X 1 := biprod.snd
  let j : X.X 1 ⟶ (X.X 1 ⊞ X.X 2) := biprod.inl
  have hd : (obj X).d 0 1 = p ≫ j := obj_d X 0
  have h : i ≫ (p ≫ j) = 0 :=
    (congrArg (fun d => i ≫ d) hd).symm.trans ((obj X).iCycles_d 0 1)
  change i ≫ p = 0
  apply (cancel_mono j).1
  exact (Category.assoc i p j).trans (h.trans zero_comp.symm)

def cyclesZeroIsoInv (X : CochainComplex C ℕ) : X.X 0 ⟶ (obj X).cycles 0 :=
  (obj X).liftCycles (i := 0) (biprod.lift (𝟙 _) 0) 1 (by simp) (by
    let i : X.X 0 ⟶ (X.X 0 ⊞ X.X 1) := biprod.lift (𝟙 (X.X 0)) 0
    let p : (X.X 0 ⊞ X.X 1) ⟶ X.X 1 := biprod.snd
    let j : X.X 1 ⟶ (X.X 1 ⊞ X.X 2) := biprod.inl
    have hd : (obj X).d 0 1 = p ≫ j := obj_d X 0
    have hi : i ≫ p = 0 := biprod.lift_snd _ _
    change i ≫ (obj X).d 0 1 = 0
    exact (congrArg (fun d => i ≫ d) hd).trans
      ((Category.assoc i p j).symm.trans ((congrArg (fun a => a ≫ j) hi).trans zero_comp)))

@[reassoc (attr := simp)]
theorem cyclesZeroIsoInv_iCycles (X : CochainComplex C ℕ) :
    cyclesZeroIsoInv X ≫ (obj X).iCycles 0 = biprod.lift (𝟙 _) 0 :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

/-- The cycle kernel of the cofree differential is its first coordinate. -/
def cyclesZeroIso (X : CochainComplex C ℕ) : (obj X).cycles 0 ≅ X.X 0 where
  hom := (obj X).iCycles 0 ≫ biprod.fst
  inv := cyclesZeroIsoInv X
  hom_inv_id := by
    let P := X.X 0 ⊞ X.X 1
    let k : (obj X).cycles 0 ⟶ P := (obj X).iCycles 0
    let f : P ⟶ X.X 0 := biprod.fst
    let s : P ⟶ X.X 1 := biprod.snd
    let a : X.X 0 ⟶ P := biprod.lift (𝟙 (X.X 0)) 0
    let i := cyclesZeroIsoInv X
    have hi : i ≫ k = a := cyclesZeroIsoInv_iCycles X
    have hf : a ≫ f = 𝟙 (X.X 0) := biprod.lift_fst _ _
    have hs : a ≫ s = 0 := biprod.lift_snd _ _
    have hk : k ≫ s = 0 := cofree_iCycles_snd X
    have h : (k ≫ f) ≫ a = k := by
      apply biprod.hom_ext
      · change ((k ≫ f) ≫ a) ≫ f = k ≫ f
        rw [Category.assoc (k ≫ f) a f, hf, Category.comp_id]
      · change ((k ≫ f) ≫ a) ≫ s = k ≫ s
        rw [Category.assoc (k ≫ f) a s, hs, hk, comp_zero]
    apply (cancel_mono ((obj X).iCycles 0)).1
    change ((k ≫ f) ≫ i) ≫ k = 𝟙 _ ≫ k
    exact (Category.assoc (k ≫ f) i k).trans
      ((congrArg (fun g => (k ≫ f) ≫ g) hi).trans (h.trans (Category.id_comp k).symm))
  inv_hom_id := by
    let k : (obj X).cycles 0 ⟶ (X.X 0 ⊞ X.X 1) := (obj X).iCycles 0
    let f : (X.X 0 ⊞ X.X 1) ⟶ X.X 0 := biprod.fst
    let a : X.X 0 ⟶ (X.X 0 ⊞ X.X 1) := biprod.lift (𝟙 (X.X 0)) 0
    let i := cyclesZeroIsoInv X
    have hi : i ≫ k = a := cyclesZeroIsoInv_iCycles X
    change i ≫ (k ≫ f) = 𝟙 (X.X 0)
    exact (Category.assoc i k f).symm.trans
      ((congrArg (fun g => g ≫ f) hi).trans (biprod.lift_fst _ _))

@[reassoc]
theorem cyclesZeroIso_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    cyclesMap (map f) 0 ≫ (cyclesZeroIso Y).hom =
      (cyclesZeroIso X).hom ≫ f.f 0 := by
  let kX : (obj X).cycles 0 ⟶ (X.X 0 ⊞ X.X 1) := (obj X).iCycles 0
  let kY : (obj Y).cycles 0 ⟶ (Y.X 0 ⊞ Y.X 1) := (obj Y).iCycles 0
  let pX : (X.X 0 ⊞ X.X 1) ⟶ X.X 0 := biprod.fst
  let pY : (Y.X 0 ⊞ Y.X 1) ⟶ Y.X 0 := biprod.fst
  let a := biprod.map (f.f 0) (f.f 1)
  let g := cyclesMap (map f) 0
  have hg : g ≫ kY = kX ≫ a := cyclesMap_i (map f) 0
  have ha : a ≫ pY = pX ≫ f.f 0 := biprod.map_fst (f.f 0) (f.f 1)
  have hx : (cyclesZeroIso X).hom = kX ≫ pX := rfl
  have hy : (cyclesZeroIso Y).hom = kY ≫ pY := rfl
  have h : g ≫ (kY ≫ pY) = (kX ≫ pX) ≫ f.f 0 :=
    (Category.assoc g kY pY).symm.trans
      ((congrArg (fun u => u ≫ pY) hg).trans ((Category.assoc kX a pY).trans
        ((congrArg (fun u => kX ≫ u) ha).trans (Category.assoc kX pX (f.f 0)).symm)))
  exact (congrArg (fun u => g ≫ u) hy).trans
    (h.trans (congrArg (fun u => u ≫ f.f 0) hx).symm)

/-- The natural first-coordinate comparison. -/
def cyclesZeroFunctorIso : functor (C := C) ⋙ cyclesZeroFunctor ≅
    HomologicalComplex.eval C (ComplexShape.up ℕ) 0 :=
  NatIso.ofComponents cyclesZeroIso (fun f => cyclesZeroIso_naturality f)

theorem cofree_iCycles_pi (X : CochainComplex C ℕ) :
    (obj X).iCycles 0 ≫ (piObj X).f 0 = (cyclesZeroIso X).hom ≫ (-X.d 0 1) := by
  let P := X.X 0 ⊞ X.X 1
  let i : (obj X).cycles 0 ⟶ P := (obj X).iCycles 0
  let p : P ⟶ X.X 0 := biprod.fst
  let q : P ⟶ X.X 1 := biprod.snd
  let d := X.d 0 1
  let a : P ⟶ X.X 1 := (piObj X).f 0
  have ha : a = p ≫ (-d) + q ≫ 𝟙 (X.X 1) := biprod.desc_eq
  have hq : i ≫ q = 0 := cofree_iCycles_snd X
  have hi : (cyclesZeroIso X).hom = i ≫ p := rfl
  have hzero : i ≫ (q ≫ 𝟙 (X.X 1)) = 0 :=
    (congrArg (fun u => i ≫ u) (Category.comp_id q)).trans hq
  have h : i ≫ (p ≫ (-d) + q ≫ 𝟙 (X.X 1)) = (i ≫ p) ≫ (-d) :=
    (Preadditive.comp_add _ _ _ i (p ≫ (-d)) (q ≫ 𝟙 (X.X 1))).trans
      ((congrArg (fun u => i ≫ (p ≫ (-d)) + u) hzero).trans
        ((add_zero _).trans (Category.assoc i p (-d)).symm))
  exact (congrArg (fun u => i ≫ u) ha).trans
    (h.trans (congrArg (fun u => u ≫ (-d)) hi).symm)

/-- On cycles, the resolution differential is the negative original differential. -/
@[reassoc]
theorem cyclesZero_step_differential (X : CochainComplex C ℕ) :
    cyclesMap (piObj X ≫ etaObj (sigmaObj X)) 0 ≫ (cyclesZeroIso (sigmaObj X)).hom =
      (cyclesZeroIso X).hom ≫ (-X.d 0 1) := by
  let Y := sigmaObj X
  let i : (obj X).cycles 0 ⟶ (X.X 0 ⊞ X.X 1) := (obj X).iCycles 0
  let j : (obj Y).cycles 0 ⟶ (Y.X 0 ⊞ Y.X 1) := (obj Y).iCycles 0
  let p : (Y.X 0 ⊞ Y.X 1) ⟶ Y.X 0 := biprod.fst
  let a : Y.X 0 ⟶ (Y.X 0 ⊞ Y.X 1) := (etaObj Y).f 0
  let b : (X.X 0 ⊞ X.X 1) ⟶ Y.X 0 := (piObj X).f 0
  let g := cyclesMap (piObj X ≫ etaObj Y) 0
  have hg : g ≫ j = i ≫ (b ≫ a) := cyclesMap_i (piObj X ≫ etaObj Y) 0
  have ha : a ≫ p = 𝟙 (Y.X 0) := desc_f_fst (fun k => 𝟙 (Y.X k)) 0
  have h : g ≫ (j ≫ p) = i ≫ b := by
    rw [← Category.assoc g j p, hg, Category.assoc i (b ≫ a) p,
      Category.assoc b a p, ha, Category.comp_id]
  have hj : (cyclesZeroIso Y).hom = j ≫ p := rfl
  exact (congrArg (fun u => g ≫ u) hj).trans (h.trans (cofree_iCycles_pi X))

def sign (n : ℕ) : ℤ := (-1 : ℤ) ^ n

@[simp] theorem sign_zero : sign 0 = 1 := rfl
theorem sign_succ (n : ℕ) : sign (n + 1) = -sign n := by simp [sign, pow_succ]

theorem sign_mul_self (n : ℕ) : sign n * sign n = 1 := by
  change ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1
  rw [← mul_pow]
  simp

/-- The involutive scalar sign as an endomorphism isomorphism. -/
def signIso (V : C) (n : ℕ) : V ≅ V where
  hom := sign n • 𝟙 V
  inv := sign n • 𝟙 V
  hom_inv_id := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      smul_smul, sign_mul_self, one_smul]
  inv_hom_id := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      smul_smul, sign_mul_self, one_smul]

def triangular (r : ℕ) : ℕ := r * (r + 1) / 2

theorem triangular_succ (r : ℕ) : triangular (r + 1) = triangular r + (r + 1) := by
  dsimp only [triangular]
  have h : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h]
  omega

def comparisonSign (r : ℕ) : ℤ := sign (triangular r)

theorem comparisonSign_succ (r : ℕ) :
    comparisonSign (r + 1) = comparisonSign r * sign (r + 1) := by
  rw [comparisonSign, triangular_succ]
  exact pow_add _ _ _

theorem comparisonSign_succ_cancel (r : ℕ) :
    sign (r + 1) * comparisonSign (r + 1) = comparisonSign r := by
  rw [comparisonSign_succ]
  calc
    _ = comparisonSign r * (sign (r + 1) * sign (r + 1)) := by ring
    _ = _ := by rw [sign_mul_self, mul_one]

section InjectiveCoefficients

variable [∀ V : C, Injective V]

abbrev model : CategoryTheory.FunctorialInjectiveStep (CochainComplex C ℕ) := stepModel

/-- The iterated signed tail retains the literal original coefficient. -/
def syzygyObjEq (X : CochainComplex C ℕ) : ∀ (r n : ℕ),
    (((model (C := C)).syzygyFunctor r).obj X).X n = X.X (r + n)
  | 0, n => by simp only [CategoryTheory.FunctorialInjectiveStep.syzygyFunctor,
      Functor.id_obj, Nat.zero_add]
  | r + 1, n => by
      change (((model (C := C)).syzygyFunctor r).obj X).X (n + 1) = X.X ((r + 1) + n)
      rw [syzygyObjEq X r (n + 1)]
      congr 1
      omega

def syzygyXIso (X : CochainComplex C ℕ) (r n : ℕ) :
    (((model (C := C)).syzygyFunctor r).obj X).X n ≅ X.X (r + n) :=
  eqToIso (syzygyObjEq X r n)

theorem syzygyXIso_succ (X : CochainComplex C ℕ) (r n : ℕ) :
    syzygyXIso X (r + 1) n = syzygyXIso X r (n + 1) ≪≫
      eqToIso (congrArg X.X (show r + (n + 1) = (r + 1) + n by omega)) := by
  apply Iso.ext
  let h : r + (n + 1) = (r + 1) + n := by omega
  change eqToHom (syzygyObjEq X (r + 1) n) =
    eqToHom (syzygyObjEq X r (n + 1)) ≫ eqToHom (congrArg X.X h)
  exact (eqToHom_trans (syzygyObjEq X r (n + 1)) (congrArg X.X h)).symm

theorem syzygyXIso_succ_zero (X : CochainComplex C ℕ) (r : ℕ) :
    syzygyXIso X (r + 1) 0 = syzygyXIso X r 1 := by
  apply Iso.ext
  rfl

@[reassoc]
theorem syzygyXIso_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) (r n : ℕ) :
    (((model (C := C)).syzygyFunctor r).map f).f n ≫ (syzygyXIso Y r n).hom =
      (syzygyXIso X r n).hom ≫ f.f (r + n) := by
  have reindex {i j : ℕ} (h : i = j) :
      f.f i ≫ eqToHom (congrArg Y.X h) = eqToHom (congrArg X.X h) ≫ f.f j := by
    subst j
    exact (Category.comp_id (f.f i)).trans (Category.id_comp (f.f i)).symm
  induction r generalizing n with
  | zero =>
      let h : n = 0 + n := (Nat.zero_add n).symm
      exact reindex h
  | succ r ih =>
      let h : r + (n + 1) = (r + 1) + n := by omega
      let eX := eqToHom (congrArg X.X h)
      let eY := eqToHom (congrArg Y.X h)
      let a := (syzygyXIso X r (n + 1)).hom
      let b := (syzygyXIso Y r (n + 1)).hom
      let g := (((model (C := C)).syzygyFunctor r).map f).f (n + 1)
      have ha : (syzygyXIso X (r + 1) n).hom = a ≫ eX :=
        congrArg Iso.hom (syzygyXIso_succ X r n)
      have hb : (syzygyXIso Y (r + 1) n).hom = b ≫ eY :=
        congrArg Iso.hom (syzygyXIso_succ Y r n)
      have hi : g ≫ b = a ≫ f.f (r + (n + 1)) := ih (n + 1)
      have hh : g ≫ (b ≫ eY) = (a ≫ eX) ≫ f.f ((r + 1) + n) := by
        rw [← Category.assoc g b eY, hi, Category.assoc a (f.f (r + (n + 1))) eY,
          reindex h, ← Category.assoc a eX]
      change g ≫ (syzygyXIso Y (r + 1) n).hom =
        (syzygyXIso X (r + 1) n).hom ≫ f.f ((r + 1) + n)
      exact (congrArg (fun u => g ≫ u) hb).trans
        (hh.trans (congrArg (fun u => u ≫ f.f ((r + 1) + n)) ha).symm)

/-- Iteration of the cokernel tail multiplies the original differential by `(-1)^r`. -/
@[reassoc]
theorem syzygyXIso_d (X : CochainComplex C ℕ) (r n : ℕ) :
    (((model (C := C)).syzygyFunctor r).obj X).d n (n + 1) ≫
        (syzygyXIso X r (n + 1)).hom =
      (syzygyXIso X r n).hom ≫ (sign r • X.d (r + n) (r + (n + 1))) := by
  have reindex {i i' j j' : ℕ} (hi : i = i') (hj : j = j') (z : ℤ) :
      (z • X.d i j) ≫ eqToHom (congrArg X.X hj) =
        eqToHom (congrArg X.X hi) ≫ (z • X.d i' j') := by
    subst i' j'
    exact (Category.comp_id (z • X.d i j)).trans (Category.id_comp (z • X.d i j)).symm
  induction r generalizing n with
  | zero =>
      let hi : n = 0 + n := (Nat.zero_add n).symm
      let hj : n + 1 = 0 + (n + 1) := (Nat.zero_add (n + 1)).symm
      have hsign : sign 0 • X.d n (n + 1) = X.d n (n + 1) := one_smul ℤ _
      exact (congrArg (fun u => u ≫ eqToHom (congrArg X.X hj)) hsign).symm.trans
        (reindex hi hj (sign 0))
  | succ r ih =>
      let Y := ((model (C := C)).syzygyFunctor r).obj X
      let hi : r + (n + 1) = (r + 1) + n := by omega
      let hj : r + (n + 1 + 1) = (r + 1) + (n + 1) := by omega
      let e := eqToHom (congrArg X.X hi)
      let e' := eqToHom (congrArg X.X hj)
      let a := (syzygyXIso X r (n + 1)).hom
      let b := (syzygyXIso X r (n + 1 + 1)).hom
      let d := Y.d (n + 1) (n + 1 + 1)
      let d' := X.d (r + (n + 1)) (r + (n + 1 + 1))
      let d'' := X.d ((r + 1) + n) ((r + 1) + (n + 1))
      let δ := (((model (C := C)).syzygyFunctor (r + 1)).obj X).d n (n + 1)
      have hδ : δ = -d := sigmaObj_d Y n
      have ha : (syzygyXIso X (r + 1) n).hom = a ≫ e :=
        congrArg Iso.hom (syzygyXIso_succ X r n)
      have hb : (syzygyXIso X (r + 1) (n + 1)).hom = b ≫ e' :=
        congrArg Iso.hom (syzygyXIso_succ X r (n + 1))
      have hsign : -(sign r • d') = sign (r + 1) • d' := by rw [sign_succ, neg_smul]
      have hneg : (-d) ≫ b = a ≫ (sign (r + 1) • d') :=
        (Preadditive.neg_comp d b).trans ((congrArg Neg.neg (ih (n + 1))).trans
          ((Preadditive.comp_neg a (sign r • d')).symm.trans
            (congrArg (fun u => a ≫ u) hsign)))
      have hh : (-d) ≫ (b ≫ e') = (a ≫ e) ≫ (sign (r + 1) • d'') := by
        rw [← Category.assoc (-d) b e', hneg, Category.assoc a (sign (r + 1) • d') e',
          reindex hi hj (sign (r + 1)), ← Category.assoc a e]
      change δ ≫ (syzygyXIso X (r + 1) (n + 1)).hom =
        (syzygyXIso X (r + 1) n).hom ≫ (sign (r + 1) • d'')
      exact (congrArg₂ (fun u v => u ≫ v) hδ hb).trans
        (hh.trans (congrArg (fun u => u ≫ (sign (r + 1) • d'')) ha).symm)

def resolutionCycleCoordinates (X : CochainComplex C ℕ) (r : ℕ) :
    (cyclesZeroFunctor (C := C)).obj
      (((model (C := C)).termFunctor r).obj X) ≅ X.X r :=
  cyclesZeroIso (((model (C := C)).syzygyFunctor r).obj X) ≪≫ syzygyXIso X r 0

/-- The resolution differential in the original cycle coordinates is `(-1)^(r+1)d`. -/
@[reassoc]
theorem resolutionCycleCoordinates_d (X : CochainComplex C ℕ) (r : ℕ) :
    (cyclesZeroFunctor (C := C)).map ((model (C := C)).differential X r) ≫
        (resolutionCycleCoordinates X (r + 1)).hom =
      (resolutionCycleCoordinates X r).hom ≫ (sign (r + 1) • X.d r (r + 1)) := by
  let Y := ((model (C := C)).syzygyFunctor r).obj X
  let f := cyclesMap (piObj Y ≫ etaObj (sigmaObj Y)) 0
  let a := (cyclesZeroIso Y).hom
  let b : (obj (sigmaObj Y)).cycles 0 ⟶ Y.X 1 := (cyclesZeroIso (sigmaObj Y)).hom
  let u : Y.X 0 ⟶ X.X r := (syzygyXIso X r 0).hom
  let v : Y.X 1 ⟶ X.X (r + 1) := (syzygyXIso X r 1).hom
  let w : Y.X 1 ⟶ X.X (r + 1) := (syzygyXIso X (r + 1) 0).hom
  let d := Y.d 0 1
  let d' := X.d r (r + 1)
  let δ := sign (r + 1) • d'
  have hw : w = v := congrArg Iso.hom (syzygyXIso_succ_zero X r)
  have hstep : f ≫ b = a ≫ (-d) := cyclesZero_step_differential Y
  have hd : d ≫ v = u ≫ (sign r • d') := syzygyXIso_d X r 0
  have hsign : -(sign r • d') = δ := by
    change -(sign r • d') = sign (r + 1) • d'
    rw [sign_succ, neg_smul]
  have hneg : (-d) ≫ v = u ≫ δ :=
    (Preadditive.neg_comp d v).trans ((congrArg Neg.neg hd).trans
      ((Preadditive.comp_neg u (sign r • d')).symm.trans
        (congrArg (fun g => u ≫ g) hsign)))
  have hsource : f ≫ (b ≫ w) = (a ≫ (-d)) ≫ v :=
    (congrArg (fun g => f ≫ (b ≫ g)) hw).trans
      ((Category.assoc f b v).symm.trans (congrArg (fun g => g ≫ v) hstep))
  have htarget : (a ≫ (-d)) ≫ v = (a ≫ u) ≫ δ :=
    (Category.assoc a (-d) v).trans
      ((congrArg (fun g => a ≫ g) hneg).trans (Category.assoc a u δ).symm)
  exact hsource.trans htarget

/-- Applying cycles₀ to the supplied resolution gives the original complex with its degree sign. -/
def mappedResolutionCyclesIso (X : CochainComplex C ℕ) :
    ((cyclesZeroFunctor (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((model (C := C)).cocomplex X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => resolutionCycleCoordinates X r ≪≫ signIso (X.X r) (triangular r))
    (fun r s hrs => by
      obtain rfl : s = r + 1 := (show r + 1 = s from hrs).symm
      symm
      let F := cyclesZeroFunctor (C := C)
      let M := model (C := C)
      let a : F.obj ((M.cocomplex X).X r) ⟶ X.X r :=
        (resolutionCycleCoordinates X r).hom
      let b : F.obj ((M.cocomplex X).X (r + 1)) ⟶ X.X (r + 1) :=
        (resolutionCycleCoordinates X (r + 1)).hom
      let u := (signIso (X.X r) (triangular r)).hom
      let v := (signIso (X.X (r + 1)) (triangular (r + 1))).hom
      let d := X.d r (r + 1)
      let δ := sign (r + 1) • d
      let g := F.map ((M.cocomplex X).d r (r + 1))
      have hg : g = F.map (M.differential X r) := F.congr_map (M.cocomplex_d X r)
      have h : g ≫ b = a ≫ δ :=
        (congrArg (fun f => f ≫ b) hg).trans (resolutionCycleCoordinates_d X r)
      have hsign : δ ≫ v = u ≫ d := by
        change (sign (r + 1) • d) ≫ (comparisonSign (r + 1) • 𝟙 (X.X (r + 1))) =
          (comparisonSign r • 𝟙 (X.X r)) ≫ d
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id,
          smul_smul, comparisonSign_succ_cancel, Preadditive.zsmul_comp, Category.id_comp]
      exact (Category.assoc g b v).symm.trans
        ((congrArg (fun f => f ≫ v) h).trans ((Category.assoc a δ v).trans
          ((congrArg (fun f => a ≫ f) hsign).trans (Category.assoc a u d).symm))))

@[reassoc]
theorem mappedResolutionCyclesIso_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    ((cyclesZeroFunctor (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((model (C := C)).cocomplexMap f) ≫ (mappedResolutionCyclesIso Y).hom =
      (mappedResolutionCyclesIso X).hom ≫ f := by
  apply HomologicalComplex.hom_ext
  intro r
  let T := (model (C := C)).syzygyFunctor r
  let p := T.map f
  let g := cyclesMap (map p) 0
  let a := (cyclesZeroIso (T.obj X)).hom
  let b := (cyclesZeroIso (T.obj Y)).hom
  let eX := (syzygyXIso X r 0).hom
  let eY := (syzygyXIso Y r 0).hom
  let u := (signIso (X.X r) (triangular r)).hom
  let v := (signIso (Y.X r) (triangular r)).hom
  have h₁ : g ≫ b = a ≫ p.f 0 := cyclesZeroIso_naturality p
  have h₂ : p.f 0 ≫ eY = eX ≫ f.f r := syzygyXIso_naturality f r 0
  have h : g ≫ (b ≫ eY) = (a ≫ eX) ≫ f.f r := by
    rw [← Category.assoc g b eY, h₁, Category.assoc a (p.f 0) eY, h₂,
      ← Category.assoc a eX]
  have hsign : f.f r ≫ v = u ≫ f.f r := by
    change f.f r ≫ (comparisonSign r • 𝟙 (Y.X r)) =
      (comparisonSign r • 𝟙 (X.X r)) ≫ f.f r
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
  exact (Category.assoc g (b ≫ eY) v).symm.trans
    ((congrArg (fun q => q ≫ v) h).trans
      ((Category.assoc (a ≫ eX) (f.f r) v).trans
        ((congrArg (fun q => (a ≫ eX) ≫ q) hsign).trans
          (Category.assoc (a ≫ eX) u (f.f r)).symm)))

/-- The supplied cofree resolution computes the right-derived cycles functor as ordinary cohomology. -/
def rightDerivedCyclesZeroIso (X : CochainComplex C ℕ) (r : ℕ) :
    ((cyclesZeroFunctor (C := C)).rightDerived r).obj X ≅ X.homology r :=
  (injectiveResolution X).isoRightDerivedObj cyclesZeroFunctor r ≪≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) r).mapIso
      (mappedResolutionCyclesIso X)

@[reassoc]
theorem rightDerivedCyclesZeroIso_naturality {X Y : CochainComplex C ℕ}
    (f : X ⟶ Y) (r : ℕ) :
    ((cyclesZeroFunctor (C := C)).rightDerived r).map f ≫ (rightDerivedCyclesZeroIso Y r).hom =
      (rightDerivedCyclesZeroIso X r).hom ≫ homologyMap f r := by
  let F := cyclesZeroFunctor (C := C)
  let I := injectiveResolution X
  let J := injectiveResolution Y
  let φ : I.cocomplex ⟶ J.cocomplex := (model (C := C)).cocomplexMap f
  let s := ((CochainComplex.single₀ (CochainComplex C ℕ)).map f).f 0
  have hs : s = f := CochainComplex.single₀_map_f_zero f
  have hφ : I.ι.f 0 ≫ φ.f 0 = s ≫ J.ι.f 0 :=
    ((model (C := C)).injectiveResolutionHom f).ι_f_zero_comp_hom_f_zero
  have hcomm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 :=
    hφ.trans (congrArg (fun v => v ≫ J.ι.f 0) hs)
  let g := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let a := (I.isoRightDerivedObj F r).hom
  let b := (J.isoRightDerivedObj F r).hom
  let eX := (mappedResolutionCyclesIso X).hom
  let eY := (mappedResolutionCyclesIso Y).hom
  have hR : (F.rightDerived r).map f ≫ b = a ≫ homologyMap g r :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hcomm F r
  have hX : g ≫ eY = eX ≫ f := mappedResolutionCyclesIso_naturality f
  have h : homologyMap g r ≫ homologyMap eY r =
      homologyMap eX r ≫ homologyMap f r :=
    (HomologicalComplex.homologyMap_comp g eY r).symm.trans
      ((congrArg (fun u => homologyMap u r) hX).trans
        (HomologicalComplex.homologyMap_comp eX f r))
  change (F.rightDerived r).map f ≫ (b ≫ homologyMap eY r) =
    (a ≫ homologyMap eX r) ≫ homologyMap f r
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun u => u ≫ homologyMap eY r) hR).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun u => a ≫ u) h).trans (Category.assoc _ _ _).symm)))

end InjectiveCoefficients
end CochainComplex.Cofree
