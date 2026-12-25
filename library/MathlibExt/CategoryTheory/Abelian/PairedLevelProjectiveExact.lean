/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import MathlibExt.CategoryTheory.Abelian.PairedLevelProjectiveComplex

/-!
# Exactness of the paired-level augmented projective complex

At a point of level `m`, the free diagram in degree `n` has two generators
when `n < m`, one generator when `n = m`, and no generators when `m < n`.
The sum of the two coefficients detects the differential kernel. A kernel
element is lifted by one actual next-level generator; the top and empty
cases are treated separately.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace CategoryTheory.PairedLevelProjectiveComplex

open CategoryTheory Limits Topology.PairedLevel

/-- The sum of the coefficients of the actual representable generators. -/
def sumCoefficient (n : ℕ) (x : PL) : (obj n).obj x →+ ℤ :=
  FreeAbelianGroup.lift fun _ => 1

/-- The coefficient of the first level point. -/
def mainCoefficient (n : ℕ) (x : PL) : (obj n).obj x →+ ℤ :=
  FreeAbelianGroup.lift fun a => if a.1 then 0 else 1

/-- The coefficient of the second level point. -/
def otherCoefficient (n : ℕ) (x : PL) : (obj n).obj x →+ ℤ :=
  FreeAbelianGroup.lift fun a => if a.1 then 1 else 0

/-- A canonical arrow from the branch of the target point at a lower level. -/
def pointArrow (n : ℕ) (x : PL) (h : n ≤ x.level) : (⟨n, x.branch⟩ : PL) ⟶ x := by
  rcases x with ⟨m, b⟩
  change n ≤ m at h
  by_cases hnm : n = m
  · subst m
    exact 𝟙 _
  · exact homOfLE (le_of_level_lt (lt_of_le_of_ne h hnm))

/-- One actual generator whenever the level lies below or at the target. -/
def pointGenerator (n : ℕ) (x : PL) (h : n ≤ x.level) : (obj n).obj x :=
  FreeAbelianGroup.of ⟨x.branch, pointArrow n x h⟩

/-- The first generator at a strictly lower level. -/
def mainGenerator (n : ℕ) (x : PL) (h : n < x.level) : (obj n).obj x :=
  FreeAbelianGroup.of ⟨false, homOfLE (le_of_level_lt h)⟩

/-- The second generator at a strictly lower level. -/
def otherGenerator (n : ℕ) (x : PL) (h : n < x.level) : (obj n).obj x :=
  FreeAbelianGroup.of ⟨true, homOfLE (le_of_level_lt h)⟩

private theorem sumCoefficient_of (n : ℕ) (x : PL) (a : Basis n x) :
    sumCoefficient n x (FreeAbelianGroup.of a) = 1 :=
  FreeAbelianGroup.lift_apply_of (fun _ : Basis n x => (1 : ℤ)) a

private theorem mainCoefficient_of (n : ℕ) (x : PL) (a : Basis n x) :
    mainCoefficient n x (FreeAbelianGroup.of a) = (if a.1 then 0 else 1) :=
  FreeAbelianGroup.lift_apply_of (fun b : Basis n x => if b.1 then (0 : ℤ) else 1) a

private theorem otherCoefficient_of (n : ℕ) (x : PL) (a : Basis n x) :
    otherCoefficient n x (FreeAbelianGroup.of a) = (if a.1 then 1 else 0) :=
  FreeAbelianGroup.lift_apply_of (fun b : Basis n x => if b.1 then (1 : ℤ) else 0) a

@[simp]
theorem sumCoefficient_pointGenerator (n : ℕ) (x : PL) (h : n ≤ x.level) :
    sumCoefficient n x (pointGenerator n x h) = 1 := by
  exact sumCoefficient_of n x ⟨x.branch, pointArrow n x h⟩

/-- The total coefficient is the sum of the two branch coefficients. -/
theorem sumCoefficient_eq (n : ℕ) (x : PL) (z : (obj n).obj x) :
    sumCoefficient n x z = mainCoefficient n x z + otherCoefficient n x z := by
  let total : FreeAbelianGroup (Basis n x) →+ ℤ := sumCoefficient n x
  let first : FreeAbelianGroup (Basis n x) →+ ℤ := mainCoefficient n x
  let second : FreeAbelianGroup (Basis n x) →+ ℤ := otherCoefficient n x
  change FreeAbelianGroup (Basis n x) at z
  change total z = first z + second z
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero total, map_zero first, map_zero second, add_zero]
  | of a =>
    have hfirst : first (FreeAbelianGroup.of a) = (if a.1 then 0 else 1) :=
      mainCoefficient_of n x a
    have hsecond : second (FreeAbelianGroup.of a) = (if a.1 then 1 else 0) :=
      otherCoefficient_of n x a
    refine Eq.trans (sumCoefficient_of n x a) ?_
    rw [hfirst, hsecond]
    rcases a with ⟨b, f⟩
    cases b
    · change (1 : ℤ) = 1 + 0
      exact (add_zero (1 : ℤ)).symm
    · change (1 : ℤ) = 0 + 1
      exact (zero_add (1 : ℤ)).symm
  | neg a ha => rw [map_neg total, map_neg first, map_neg second, ← neg_add, ha]
  | add z w hz hw =>
    rw [map_add total, map_add first, map_add second, hz, hw]
    exact add_add_add_comm _ _ _ _

/-- There are no representable generators above the level of the target point. -/
theorem eq_zero_above (n : ℕ) (x : PL) (h : x.level < n) (z : (obj n).obj x) :
    z = 0 := by
  have : IsEmpty (Basis n x) := ⟨fun a =>
    (not_le_of_gt h) (level_le_of_le a.2.le)⟩
  change FreeAbelianGroup (Basis n x) at z
  change z = (0 : FreeAbelianGroup (Basis n x))
  exact Subsingleton.elim _ _

/-- At the top level the target branch is the unique representable generator. -/
theorem basis_eq_top (n : ℕ) (x : PL) (h : n = x.level) (a : Basis n x) :
    a = ⟨x.branch, pointArrow n x (by omega)⟩ := by
  rcases x with ⟨m, b⟩
  change n = m at h
  subst m
  rcases a with ⟨c, f⟩
  have hf := f.le
  change (⟨n, c⟩ : PL) = ⟨n, b⟩ ∨ n < n at hf
  rcases hf with hf | hf
  · have hc : c = b := congrArg Topology.PairedLevel.branch hf
    subst c
    congr 1
    exact Subsingleton.elim _ _
  · omega

/-- Every top-level element is its total coefficient times the unique generator. -/
theorem expand_top (n : ℕ) (x : PL) (h : n = x.level) (z : (obj n).obj x) :
    z = sumCoefficient n x z • pointGenerator n x (by omega) := by
  have hle : n ≤ x.level := Nat.le_of_eq h
  let total : FreeAbelianGroup (Basis n x) →+ ℤ := sumCoefficient n x
  let generator : FreeAbelianGroup (Basis n x) := pointGenerator n x hle
  change FreeAbelianGroup (Basis n x) at z
  change z = total z • generator
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero total, zero_zsmul]
  | of a =>
    have ha : FreeAbelianGroup.of a = generator :=
      congrArg FreeAbelianGroup.of (basis_eq_top n x h a)
    have hc : total generator = 1 := sumCoefficient_pointGenerator n x hle
    rw [ha, hc, one_zsmul]
  | neg a ha => rw [map_neg total, neg_zsmul, ← ha]
  | add z w hz hw => rw [map_add total, add_zsmul, ← hz, ← hw]

/-- Below the target level the two coefficients give the actual two-generator expansion. -/
theorem expand_below (n : ℕ) (x : PL) (h : n < x.level) (z : (obj n).obj x) :
    z = mainCoefficient n x z • mainGenerator n x h +
      otherCoefficient n x z • otherGenerator n x h := by
  let first : FreeAbelianGroup (Basis n x) →+ ℤ := mainCoefficient n x
  let second : FreeAbelianGroup (Basis n x) →+ ℤ := otherCoefficient n x
  let mainGen : FreeAbelianGroup (Basis n x) := mainGenerator n x h
  let otherGen : FreeAbelianGroup (Basis n x) := otherGenerator n x h
  change FreeAbelianGroup (Basis n x) at z
  change z = first z • mainGen + second z • otherGen
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero first, map_zero second, zero_zsmul, zero_add]
  | of a =>
    have hfirst : first (FreeAbelianGroup.of a) = (if a.1 then 0 else 1) :=
      mainCoefficient_of n x a
    have hsecond : second (FreeAbelianGroup.of a) = (if a.1 then 1 else 0) :=
      otherCoefficient_of n x a
    rw [hfirst, hsecond]
    rcases a with ⟨b, f⟩
    cases b
    · have hf : f = homOfLE (le_of_level_lt h) := Subsingleton.elim _ _
      have hg : FreeAbelianGroup.of (⟨false, f⟩ : Basis n x) = mainGen :=
        congrArg (fun g : (⟨n, false⟩ : PL) ⟶ x =>
          FreeAbelianGroup.of (⟨false, g⟩ : Basis n x)) hf
      refine Eq.trans hg ?_
      change mainGen = (1 : ℤ) • mainGen + (0 : ℤ) • otherGen
      rw [one_zsmul, zero_zsmul, add_zero]
    · have hf : f = homOfLE (le_of_level_lt h) := Subsingleton.elim _ _
      have hg : FreeAbelianGroup.of (⟨true, f⟩ : Basis n x) = otherGen :=
        congrArg (fun g : (⟨n, true⟩ : PL) ⟶ x =>
          FreeAbelianGroup.of (⟨true, g⟩ : Basis n x)) hf
      refine Eq.trans hg ?_
      change otherGen = (0 : ℤ) • mainGen + (1 : ℤ) • otherGen
      rw [zero_zsmul, one_zsmul, zero_add]
  | neg a ha =>
    simp only [map_neg first, map_neg second, neg_zsmul, ← neg_add]
    exact congrArg (fun w : FreeAbelianGroup (Basis n x) => -w) ha
  | add z w hz hw =>
    simp only [map_add first, map_add second, add_zsmul]
    exact Eq.trans (congrArg₂ (· + ·) hz hw) (add_add_add_comm _ _ _ _)

/-- The differential is the total upper coefficient times the lower signed pair. -/
theorem d_apply (n : ℕ) (x : PL) (h : n + 1 ≤ x.level) (z : (obj (n + 1)).obj x) :
    (d n).app x z = sumCoefficient (n + 1) x z •
      (mainGenerator n x (by omega) - otherGenerator n x (by omega)) := by
  have hn : n < x.level := by omega
  let diff : FreeAbelianGroup (Basis (n + 1) x) →+ FreeAbelianGroup (Basis n x) :=
    ((d n).app x).hom
  let total : FreeAbelianGroup (Basis (n + 1) x) →+ ℤ := sumCoefficient (n + 1) x
  let delta : FreeAbelianGroup (Basis n x) := mainGenerator n x hn - otherGenerator n x hn
  change FreeAbelianGroup (Basis (n + 1) x) at z
  change diff z = total z • delta
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero diff, map_zero total, zero_zsmul]
  | of a =>
    rcases a with ⟨b, f⟩
    have hm : mainArrow n b ≫ f = homOfLE (le_of_level_lt hn) := Subsingleton.elim _ _
    have ho : otherArrow n b ≫ f = homOfLE (le_of_level_lt hn) := Subsingleton.elim _ _
    have hm' : FreeAbelianGroup.of (⟨false, mainArrow n b ≫ f⟩ : Basis n x) =
        mainGenerator n x hn :=
      congrArg (fun g : main n ⟶ x => FreeAbelianGroup.of (⟨false, g⟩ : Basis n x)) hm
    have ho' : FreeAbelianGroup.of (⟨true, otherArrow n b ≫ f⟩ : Basis n x) =
        otherGenerator n x hn :=
      congrArg (fun g : other n ⟶ x => FreeAbelianGroup.of (⟨true, g⟩ : Basis n x)) ho
    have ht : total (FreeAbelianGroup.of ⟨b, f⟩) = 1 :=
      sumCoefficient_of (n + 1) x ⟨b, f⟩
    have hd : diff (FreeAbelianGroup.of ⟨b, f⟩) =
        FreeAbelianGroup.of (⟨false, mainArrow n b ≫ f⟩ : Basis n x) -
          FreeAbelianGroup.of (⟨true, otherArrow n b ≫ f⟩ : Basis n x) :=
      d_of n x b f
    rw [ht, one_zsmul]
    exact Eq.trans hd (congrArg₂ (· - ·) hm' ho')
  | neg a ha => rw [map_neg diff, map_neg total, neg_zsmul, ha]
  | add z w hz hw => rw [map_add diff, map_add total, add_zsmul, hz, hw]

/-- The first coefficient detects the signed lower image. -/
theorem mainCoefficient_d (n : ℕ) (x : PL) (h : n + 1 ≤ x.level)
    (z : (obj (n + 1)).obj x) :
    mainCoefficient n x ((d n).app x z) = sumCoefficient (n + 1) x z := by
  have hn : n < x.level := by omega
  let diff : FreeAbelianGroup (Basis (n + 1) x) →+ FreeAbelianGroup (Basis n x) :=
    ((d n).app x).hom
  let first : FreeAbelianGroup (Basis n x) →+ ℤ := mainCoefficient n x
  let mainGen : FreeAbelianGroup (Basis n x) := mainGenerator n x hn
  let otherGen : FreeAbelianGroup (Basis n x) := otherGenerator n x hn
  change FreeAbelianGroup (Basis (n + 1) x) at z
  let coefficient : ℤ := sumCoefficient (n + 1) x z
  have hm : first mainGen = 1 :=
    mainCoefficient_of n x ⟨false, homOfLE (le_of_level_lt hn)⟩
  have ho : first otherGen = 0 :=
    mainCoefficient_of n x ⟨true, homOfLE (le_of_level_lt hn)⟩
  have hd : diff z = coefficient • (mainGen - otherGen) := d_apply n x h z
  change first (diff z) = coefficient
  rw [hd, map_zsmul first, map_sub first, hm, ho, sub_zero, Int.zsmul_eq_mul, mul_one]

/-- The differential kernel is exactly the total-coefficient kernel, including empty stalks. -/
theorem d_zero_iff (n : ℕ) (x : PL) (z : (obj (n + 1)).obj x) :
    (d n).app x z = 0 ↔ sumCoefficient (n + 1) x z = 0 := by
  by_cases h : x.level < n + 1
  · rw [eq_zero_above (n + 1) x h z]
    simp
  have hn : n + 1 ≤ x.level := by omega
  constructor
  · intro hz
    have hh := congrArg (mainCoefficient n x) hz
    simpa only [mainCoefficient_d n x hn, map_zero] using hh
  · intro hz
    rw [d_apply n x hn, hz, zero_zsmul]

/-- A zero-total-coefficient element lifts through the actual next differential. -/
theorem lift_sum_zero (n : ℕ) (x : PL) (z : (obj n).obj x)
    (h : sumCoefficient n x z = 0) : ∃ w : (obj (n + 1)).obj x, (d n).app x w = z := by
  by_cases hn : n < x.level
  · have hb : otherCoefficient n x z = -mainCoefficient n x z := by
      have hh := sumCoefficient_eq n x z
      omega
    have hz : z = mainCoefficient n x z •
        (mainGenerator n x hn - otherGenerator n x hn) := by
      calc
        z = mainCoefficient n x z • mainGenerator n x hn +
            otherCoefficient n x z • otherGenerator n x hn := expand_below n x hn z
        _ = _ := by rw [hb, zsmul_sub, neg_zsmul, sub_eq_add_neg]
    have hnext : n + 1 ≤ x.level := by omega
    let generator : FreeAbelianGroup (Basis (n + 1) x) := pointGenerator (n + 1) x hnext
    let total : FreeAbelianGroup (Basis (n + 1) x) →+ ℤ := sumCoefficient (n + 1) x
    let coefficient : ℤ := mainCoefficient n x z
    have hc : total generator = 1 := sumCoefficient_pointGenerator (n + 1) x hnext
    have ht : total (coefficient • generator) = coefficient := by
      rw [map_zsmul total, hc, Int.zsmul_eq_mul, mul_one]
    refine ⟨coefficient • generator, ?_⟩
    have hd : (d n).app x (coefficient • generator) =
        total (coefficient • generator) • (mainGenerator n x hn - otherGenerator n x hn) :=
      d_apply n x hnext (coefficient • generator)
    exact Eq.trans hd
      ((congrArg (fun a : ℤ => a • (mainGenerator n x hn - otherGenerator n x hn)) ht).trans
        hz.symm)
  · by_cases he : n = x.level
    · have hz := expand_top n x he z
      rw [h, zero_zsmul] at hz
      exact ⟨0, by simp [hz]⟩
    · have hz := eq_zero_above n x (by omega) z
      exact ⟨0, by simp [hz]⟩

/-- The literal augmentation is the total-coefficient map. -/
theorem augmentation_apply (x : PL) (z : (obj 0).obj x) :
    augmentation.app x z = sumCoefficient 0 x z := by
  let aug : FreeAbelianGroup (Basis 0 x) →+ ℤ := (augmentation.app x).hom
  let total : FreeAbelianGroup (Basis 0 x) →+ ℤ := sumCoefficient 0 x
  have hh : aug = total := by
    refine FreeAbelianGroup.lift_ext aug total ?_
    rintro ⟨b, f⟩
    have ha : aug (FreeAbelianGroup.of ⟨b, f⟩) = 1 := augmentation_of x b f
    have ht : total (FreeAbelianGroup.of ⟨b, f⟩) = 1 :=
      sumCoefficient_of 0 x ⟨b, f⟩
    exact ha.trans ht.symm
  exact DFunLike.congr_fun hh z

/-- The constant augmentation is epic, using a concrete degree-zero generator at every point. -/
instance augmentation_epi : Epi augmentation := by
  apply (NatTrans.epi_iff_epi_app augmentation).2
  intro x
  apply (AddCommGrpCat.epi_iff_surjective (augmentation.app x)).2
  intro a
  let coefficient : ℤ := a
  let generator : FreeAbelianGroup (Basis 0 x) := pointGenerator 0 x (Nat.zero_le _)
  let total : FreeAbelianGroup (Basis 0 x) →+ ℤ := sumCoefficient 0 x
  refine ⟨coefficient • generator, ?_⟩
  refine Eq.trans (augmentation_apply x (coefficient • generator)) ?_
  change total (coefficient • generator) = coefficient
  have hc : total generator = 1 := sumCoefficient_pointGenerator 0 x (Nat.zero_le _)
  rw [map_zsmul total, hc, Int.zsmul_eq_mul, mul_one]

/-- Exactness of abelian-group diagrams follows from exactness at every evaluation. -/
theorem exact_of_evaluation (S : ShortComplex (PL ⥤ AddCommGrpCat))
    (h : ∀ x : PL, (S.map ((evaluation PL AddCommGrpCat).obj x)).Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  apply (Functor.isZero_iff _).2
  intro x
  exact (((S.map ((evaluation PL AddCommGrpCat).obj x)).exact_iff_isZero_homology).1
    (h x)).of_iso (ShortComplex.mapHomologyIso S ((evaluation PL AddCommGrpCat).obj x)).symm

/-- The genuine three consecutive degrees are exact. -/
theorem consecutive_exact (n : ℕ) :
    (ShortComplex.mk (d (n + 1)) (d n) (d_comp_d n)).Exact := by
  apply exact_of_evaluation
  intro x
  apply (ShortComplex.ab_exact_iff _).2
  intro z hz
  exact lift_sum_zero (n + 1) x z ((d_zero_iff n x z).1 hz)

/-- The genuine augmentation sequence is exact. -/
theorem augmentation_exact :
    (ShortComplex.mk (d 0) augmentation d_augmentation).Exact := by
  apply exact_of_evaluation
  intro x
  apply (ShortComplex.ab_exact_iff _).2
  intro z hz
  exact lift_sum_zero 0 x z ((augmentation_apply x z).symm.trans hz)

end CategoryTheory.PairedLevelProjectiveComplex
