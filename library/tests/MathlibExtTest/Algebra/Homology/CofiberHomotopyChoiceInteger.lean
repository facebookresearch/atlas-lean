/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Homology
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# Integral homotopy choices and nontrivial cofiber shears

The defining map is zero from the integer module in degree zero to the
integer module in degree one. A homotopy loop with component n gives the
triangular cofiber automorphism with entries 1, n, 1. The shifted-source
inclusion and target projection read n, so choices one and two both give
nonidentity maps. The same readout proves that the degree-one homology
action of the choice two is nonidentity.

The choices compose by adding integers. The native descent with target
restriction the identity changes by the corresponding loop descent.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CofiberHomotopyChoiceInteger

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex.homotopyCofiber

abbrev C := ModuleCat ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev F : ChainComplex C ℤ := (single C (.down ℤ) 0).obj Z
abbrev G : ChainComplex C ℤ := (single C (.down ℤ) 1).obj Z
abbrev arrow : F ⟶ G := 0
abbrev cone : ChainComplex C ℤ := homotopyCofiber arrow

/-- Integer multiplication, used as the selected homotopy component.
Source: derived here. -/
def integerScale (n : ℤ) : Z ⟶ Z := ModuleCat.ofHom
  { toFun := fun x => n * x
    map_add' := by intro x y; ring
    map_smul' := by intro r x; change n * (r * x) = r * (n * x); ring }

/-- Zero multiplication is the zero morphism.
Source: derived here. -/
@[simp] theorem integerScale_zero : integerScale 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (0 : ℤ) * x = 0
  ring

/-- Adding integers adds their multiplication maps.
Source: derived here. -/
theorem integerScale_add (n m : ℤ) : integerScale (n + m) = integerScale n + integerScale m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (n + m) * x = n * x + m * x
  ring

/-- Multiplication by a nonzero integer is a nonzero map.
Source: derived here. -/
theorem integerScale_ne_zero (n : ℤ) (hn : n ≠ 0) : integerScale n ≠ 0 := by
  intro e
  have q := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) e
  change n * 1 = 0 at q
  exact hn (by simpa only [mul_one] using q)

abbrev sourceSelf : F.X 0 ≅ Z := singleObjXSelf (.down ℤ) 0 Z
abbrev targetSelf : G.X 1 ≅ Z := singleObjXSelf (.down ℤ) 1 Z

/-- The component between the two actual single-complex objects.
Source: derived here. -/
def entry (n : ℤ) : F.X 0 ⟶ G.X 1 := sourceSelf.hom ≫ integerScale n ≫ targetSelf.inv

/-- The scalar entry is additive.
Source: derived here. -/
theorem entry_add (n m : ℤ) : entry (n + m) = entry n + entry m := by
  simp only [entry, integerScale_add, Preadditive.comp_add, Preadditive.add_comp]

/-- Its zero value is the zero component.
Source: derived here. -/
@[simp] theorem entry_zero : entry 0 = 0 := by
  simp only [entry, integerScale_zero, comp_zero, zero_comp]

/-- Reading the component through the native single-object charts recovers n.
Source: derived here. -/
theorem entry_read (n : ℤ) : sourceSelf.inv ≫ entry n ≫ targetSelf.hom = integerScale n := by
  simp only [entry, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The homotopy loop has only the component from degree zero to degree one.
The single-complex differentials vanish. Source: derived here. -/
def integerLoop (n : ℤ) : Homotopy (0 : F ⟶ G) 0 where
  hom i j := if hi : i = 0 then if hj : j = 1 then
    eqToHom (congrArg F.X hi) ≫ entry n ≫ eqToHom (congrArg G.X hj.symm) else 0 else 0
  zero i j hij := by
    by_cases hi : i = 0
    · by_cases hj : j = 1
      · subst i
        subst j
        exact (hij (by simp [ComplexShape.down_Rel])).elim
      · simp [hi, hj]
    · simp [hi]
  comm i := by
    simp [dNext, prevD, HomologicalComplex.dFrom, HomologicalComplex.dTo, F, G]

/-- The selected adjacent component is the integer entry.
Source: derived here. -/
@[simp] theorem integerLoop_entry (n : ℤ) : (integerLoop n).hom 0 1 = entry n := by
  simp [integerLoop]

/-- The zero integer gives the constant zero loop.
Source: derived here. -/
@[simp] theorem integerLoop_zero : integerLoop 0 = Homotopy.refl (0 : F ⟶ G) := by
  ext i j
  simp [integerLoop]

/-- Concatenation of the loops adds the chosen integers.
Source: derived here. -/
theorem integerLoop_add (n m : ℤ) :
    integerLoop (n + m) = (integerLoop n).trans (integerLoop m) := by
  apply Homotopy.ext
  funext i j
  change (integerLoop (n + m)).hom i j = (integerLoop n).hom i j + (integerLoop m).hom i j
  by_cases hi : i = 0
  · by_cases hj : j = 1
    · subst i
      subst j
      simpa only [integerLoop_entry] using entry_add n m
    · simp [integerLoop, hi, hj]
  · simp [integerLoop, hi]

/-- The integer chain shape satisfies the native incoming-index condition.
Source: derived here. -/
def cover (j : ℤ) : ∃ i, (ComplexShape.down ℤ).Rel i j :=
  ⟨j + 1, by simp [ComplexShape.down_Rel]⟩

/-- The actual cofiber shear associated to the integer loop.
Source: derived here. -/
def shear (n : ℤ) : cone ⟶ cone := homotopyChangeMap (integerLoop n) cover

/-- Zero gives the identity cofiber map.
Source: derived here. -/
@[simp] theorem shear_zero : shear 0 = 𝟙 cone := by
  rw [shear, integerLoop_zero, homotopyChangeMap_refl]

/-- Ordered composition adds the integers.
Source: derived here. -/
theorem shear_add (n m : ℤ) : shear (n + m) = shear n ≫ shear m := by
  change homotopyChangeMap (integerLoop (n + m)) cover = _
  rw [integerLoop_add, homotopyChangeMap_trans]
  rfl

/-- The source insertion used to read the off-diagonal entry.
Source: derived here. -/
def sourceProbe : Z ⟶ cone.X 1 :=
  sourceSelf.inv ≫ inlX arrow 0 1 (by simp [ComplexShape.down_Rel])

/-- The target readout in the actual cone object.
Source: derived here. -/
def targetProbe : cone.X 1 ⟶ Z := sndX arrow 1 ≫ targetSelf.hom

/-- The source and target probes recover the integer n from the shear.
Source: derived here. -/
theorem shear_read (n : ℤ) : sourceProbe ≫ (shear n).f 1 ≫ targetProbe = integerScale n := by
  calc
    _ = sourceSelf.inv ≫
        (inlX arrow 0 1 (by simp [ComplexShape.down_Rel]) ≫ (shear n).f 1 ≫ sndX arrow 1) ≫
          targetSelf.hom := by simp only [sourceProbe, targetProbe, Category.assoc]
    _ = sourceSelf.inv ≫ entry n ≫ targetSelf.hom := by
      rw [shear, inlX_homotopyChangeMap_sndX, integerLoop_entry]
    _ = integerScale n := entry_read n

/-- The identity has zero off-diagonal readout.
Source: derived here. -/
theorem identity_read : sourceProbe ≫ ((𝟙 cone : cone ⟶ cone).f 1) ≫ targetProbe = 0 := by
  simp only [sourceProbe, targetProbe, id_f, Category.id_comp, Category.assoc,
    inlX_sndX_assoc, zero_comp, comp_zero]

/-- Every nonzero integer choice is a nonidentity cofiber automorphism.
Source: derived here. -/
theorem shear_ne_id (n : ℤ) (hn : n ≠ 0) : shear n ≠ 𝟙 cone := by
  intro e
  have q := congrArg (fun f : cone ⟶ cone => sourceProbe ≫ f.f 1 ≫ targetProbe) e
  rw [shear_read, identity_read] at q
  exact integerScale_ne_zero n hn q

/-- All cone differentials vanish in this adjacent-single example.
Source: derived here. -/
theorem cone_d_zero (i j : ℤ) : cone.d i j = 0 := by
  simp [cone, arrow, homotopyCofiber, homotopyCofiber.d, F, G]

/-- The baseline descent has identity target restriction and zero homotopy.
Source: derived here. -/
def baseline : cone ⟶ G := desc arrow (𝟙 G) (Homotopy.ofEq (by simp))

/-- The baseline is the target projection in degree one.
Source: derived here. -/
theorem baseline_f_one : baseline.f 1 = sndX arrow 1 := by
  rw [baseline, desc_f arrow _ _ 1 0 (by simp [ComplexShape.down_Rel])]
  change fstX arrow 1 0 _ ≫ 0 + sndX arrow 1 ≫ 𝟙 _ = _
  simp only [comp_zero, zero_add, Category.comp_id]

/-- The shifted-source probe extends to a chain map from the degree-one single.
Source: derived here. -/
def sourceClass : G ⟶ cone := mkHomFromSingle sourceProbe (by
  intro k hk
  rw [cone_d_zero, comp_zero])

/-- The class readout of the shear is the native single map of multiplication n.
Source: derived here. -/
theorem sourceClass_shear_baseline (n : ℤ) :
    sourceClass ≫ shear n ≫ baseline = (single C (.down ℤ) 1).map (integerScale n) := by
  apply from_single_hom_ext
  change sourceClass.f 1 ≫ (shear n).f 1 ≫ baseline.f 1 = _
  rw [sourceClass, mkHomFromSingle_f, baseline_f_one, single_map_f_self]
  have q := shear_read n
  change sourceProbe ≫ (shear n).f 1 ≫ (sndX arrow 1 ≫ targetSelf.hom) = _ at q
  apply (cancel_mono targetSelf.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [q]

/-- The shifted-source class is killed by the baseline projection.
Source: derived here. -/
theorem sourceClass_baseline_zero : sourceClass ≫ baseline = 0 := by
  have q := sourceClass_shear_baseline 0
  simpa only [shear_zero, Category.id_comp, integerScale_zero, Functor.map_zero] using q

/-- The nonidentity shear remains nonidentity on the actual degree-one homology.
Source: derived here. -/
theorem shear_two_homology_ne_id : homologyMap (shear 2) 1 ≠ 𝟙 (cone.homology 1) := by
  intro e
  have q := congrArg (fun f : cone.homology 1 ⟶ cone.homology 1 =>
    homologyMap sourceClass 1 ≫ f ≫ homologyMap baseline 1) e
  simp only [← homologyMap_comp, sourceClass_shear_baseline, Category.id_comp,
    sourceClass_baseline_zero, homologyMap_zero] at q
  let t := singleObjHomologySelfIso (.down ℤ) 1 Z
  have r := congrArg (fun f : G.homology 1 ⟶ G.homology 1 => f ≫ t.hom) q
  rw [singleObjHomologySelfIso_hom_naturality, zero_comp] at r
  have z : integerScale 2 = 0 := (cancel_epi t.hom).1 (by simpa only [comp_zero] using r)
  exact integerScale_ne_zero 2 (by norm_num) z

/-- The native descent with identity restriction and the chosen integer
nullhomotopy. Source: derived here. -/
def choiceDescent (n : ℤ) : cone ⟶ G :=
  desc arrow (𝟙 G) ((Homotopy.ofEq (by simp)).trans (integerLoop n))

/-- All choices have the same actual target restriction.
Source: derived here. -/
theorem choiceDescent_restriction (n : ℤ) : inr arrow ≫ choiceDescent n = 𝟙 G := by
  exact inr_desc arrow (𝟙 G) _

/-- The integer choice changes the baseline by its loop descent.
Source: derived here. -/
theorem choiceDescent_translate (n : ℤ) :
    choiceDescent n = baseline + loopDescent (φ := arrow) (integerLoop n) := by
  exact desc_translate (𝟙 G) (Homotopy.ofEq (by simp)) (integerLoop n)

/-- A nonzero integer choice gives a genuinely different descent despite
the identical target restriction. Source: derived here. -/
theorem choiceDescent_ne_baseline (n : ℤ) (hn : n ≠ 0) : choiceDescent n ≠ baseline := by
  intro e
  have q := choiceDescent_translate n
  rw [e] at q
  have z : loopDescent (φ := arrow) (integerLoop n) = 0 := by
    calc
      _ = (baseline + loopDescent (φ := arrow) (integerLoop n)) - baseline := by abel
      _ = 0 := by rw [← q, sub_self]
  rw [loopDescent, desc_eq_zero_iff] at z
  have h := z.2 0 1
  change 0 + (integerLoop n).hom 0 1 = 0 at h
  rw [zero_add, integerLoop_entry] at h
  have r := congrArg (fun f : F.X 0 ⟶ G.X 1 => sourceSelf.inv ≫ f ≫ targetSelf.hom) h
  rw [entry_read, zero_comp, comp_zero] at r
  exact integerScale_ne_zero n hn r

end CofiberHomotopyChoiceInteger
