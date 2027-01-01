/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompositeBoundaryQuotient
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelBoundaryImageQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.Omega

/-!
# An integer/residue common boundary and its nonzero connecting obstruction

Put X = ℤ × ℤ/6 and f(z,t)=2t. The nonzero common boundary n↦(2n,0)
lands in kernel f. For g=3, the composite fg is zero, but its restricted
connecting map sends (0,1) to 2 in kernel g. The quotient comparison is
therefore not an isomorphism.

The free presentation (z,w)↦(z,3w) and its kernel (0,2n) earn the source
grade chart. Its class coming from (1,1) has the independent modulo-two
readout one. Scalar five on ℤ/6 is its own inverse and differs from the
identity; for that second arrow the restricted connecting map vanishes
and the same common-boundary grade comparison is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.KernelCompositeBoundaryQuotient

namespace KernelBoundaryIntegerResidueTests

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
abbrev P : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)
abbrev X : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ZMod 6)
abbrev Y : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)
abbrev H : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2 × ℤ)
abbrev R₂ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

def a : Z ⟶ P := ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (0, 2))
def x : Z ⟶ P := ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (2, 0))
def r : P ⟶ X := ModuleCat.ofHom
  ((LinearMap.fst ℤ ℤ ℤ).smulRight (1, 0) + (LinearMap.snd ℤ ℤ ℤ).smulRight (0, 3))
def f : X ⟶ Y := ModuleCat.ofHom ((2 : ℤ) • LinearMap.snd ℤ ℤ (ZMod 6))
def g (n : ℤ) : Y ⟶ Y := ModuleCat.ofHom (n • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6))
def t : P ⟶ H := ModuleCat.ofHom
  ((LinearMap.fst ℤ ℤ ℤ).smulRight (1, 0) + (LinearMap.snd ℤ ℤ ℤ).smulRight (0, 1))
def firstRead : X ⟶ R₂ := ModuleCat.ofHom ((LinearMap.fst ℤ ℤ (ZMod 6)).smulRight 1)
def rawWitness : X := (0, 1)

@[simp] theorem a_apply (n : ℤ) : a.hom n = (0, 2 * n) := by simp [a, smul_eq_mul, mul_comm]
@[simp] theorem x_apply (n : ℤ) : x.hom n = (2 * n, 0) := by simp [x, smul_eq_mul, mul_comm]
@[simp] theorem r_apply (z : ℤ × ℤ) : r.hom z = (z.1, z.2 • (3 : ZMod 6)) := by
  simp [r, smul_eq_mul]
@[simp] theorem f_apply (z : ℤ × ZMod 6) : f.hom z = (2 : ZMod 6) * z.2 := by
  simp [f, zsmul_eq_mul]
@[simp] theorem g_apply (n : ℤ) (z : ZMod 6) : (g n).hom z = (n : ZMod 6) * z := by
  simp [g, zsmul_eq_mul]
@[simp] theorem t_apply (z : ℤ × ℤ) : t.hom z = ((z.1 : ZMod 2), z.2) := by
  simp [t, zsmul_eq_mul, smul_eq_mul]
@[simp] theorem firstRead_apply (z : ℤ × ZMod 6) : firstRead.hom z = (z.1 : ZMod 2) := by
  simp [firstRead, zsmul_eq_mul]

theorem ar_zero : a ≫ r = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change r.hom (a.hom n) = 0
  rw [a_apply, r_apply]
  apply Prod.ext
  · rfl
  · rw [zsmul_eq_mul]
    simp only [Int.cast_mul, Int.cast_ofNat]
    calc
      (2 : ZMod 6) * (n : ZMod 6) * 3 = (2 * 3 : ZMod 6) * (n : ZMod 6) := by ring
      _ = 0 := by rw [show (2 * 3 : ZMod 6) = 0 by decide, zero_mul]
theorem rf_zero : r ≫ f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change f.hom (r.hom z) = 0
  rw [r_apply, f_apply, zsmul_eq_mul]
  calc
    (2 : ZMod 6) * ((z.2 : ZMod 6) * 3) = (2 * 3 : ZMod 6) * (z.2 : ZMod 6) := by ring
    _ = 0 := by rw [show (2 * 3 : ZMod 6) = 0 by decide, zero_mul]
theorem xt_zero : x ≫ t = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change t.hom (x.hom n) = 0
  rw [x_apply, t_apply]
  apply Prod.ext
  · change ((2 * n : ℤ) : ZMod 2) = 0
    simp only [Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · rfl

theorem ar_exact : (ShortComplex.mk a r ar_zero).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  rintro ⟨z, w⟩ hw
  change r.hom ((z, w) : ℤ × ℤ) = (0 : ℤ × ZMod 6) at hw
  have hpair : (z, w • (3 : ZMod 6)) = ((0, 0) : ℤ × ZMod 6) :=
    Eq.trans (r_apply (z, w)).symm hw
  have hz : z = 0 := congrArg (fun q : ℤ × ZMod 6 => q.1) hpair
  have h3 : w • (3 : ZMod 6) = 0 := congrArg (fun q : ℤ × ZMod 6 => q.2) hpair
  have hcast : ((3 * w : ℤ) : ZMod 6) = 0 := by
    simpa [Int.cast_mul, zsmul_eq_mul, mul_comm] using h3
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * w) 6).mp hcast
  have hkw : w = 2 * k := by omega
  refine ⟨k, ?_⟩
  change a.hom k = ((z, w) : ℤ × ℤ)
  exact (a_apply k).trans (by rw [hz, hkw])

theorem rf_exact : (ShortComplex.mk r f rf_zero).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  rintro ⟨z, w⟩ hw
  change f.hom ((z, w) : ℤ × ZMod 6) = (0 : ZMod 6) at hw
  have hw' : (2 : ZMod 6) * w = 0 := Eq.trans (f_apply (z, w)).symm hw
  have hresidue (s : ZMod 6) : (2 : ZMod 6) * s = 0 → s = 0 ∨ s = 3 := by
    have impossible (k : ZMod 6) (hk : (2 : ZMod 6) * k ≠ 0) :
        (2 : ZMod 6) * k = 0 → k = 0 ∨ k = 3 :=
      fun hzero => (hk hzero).elim
    fin_cases s
    · exact fun _ => Or.inl (rfl : (0 : ZMod 6) = 0)
    · exact impossible 1 (by decide)
    · exact impossible 2 (by decide)
    · exact fun _ => Or.inr (rfl : (3 : ZMod 6) = 3)
    · exact impossible 4 (by decide)
    · exact impossible 5 (by decide)
  rcases hresidue w hw' with h0 | h3
  · refine ⟨(z, 0), ?_⟩
    change r.hom ((z, 0) : ℤ × ℤ) = ((z, w) : ℤ × ZMod 6)
    simpa only [zero_smul, h0] using r_apply ((z, 0) : ℤ × ℤ)
  · refine ⟨(z, 1), ?_⟩
    change r.hom ((z, 1) : ℤ × ℤ) = ((z, w) : ℤ × ZMod 6)
    simpa only [one_smul, h3] using r_apply ((z, 1) : ℤ × ℤ)

theorem xt_exact : (ShortComplex.mk x t xt_zero).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  rintro ⟨z, w⟩ hw
  change t.hom ((z, w) : ℤ × ℤ) = (0 : ZMod 2 × ℤ) at hw
  have hpair : ((z : ZMod 2), w) = ((0, 0) : ZMod 2 × ℤ) :=
    Eq.trans (t_apply (z, w)).symm hw
  have hz : (z : ZMod 2) = 0 := congrArg (fun q : ZMod 2 × ℤ => q.1) hpair
  have hzw : w = 0 := congrArg (fun q : ZMod 2 × ℤ => q.2) hpair
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz
  refine ⟨k, ?_⟩
  change x.hom k = ((z, w) : ℤ × ℤ)
  change z = (2 : ℤ) * k at hk
  exact (x_apply k).trans (Prod.ext hk.symm hzw.symm)

def u : P ⟶ kernel f := CategoryTheory.KernelBoundaryImageQuotient.cycleProjection r f rf_zero
def boundary : Z ⟶ kernel f := x ≫ u
abbrev grade := cokernel (imageCompMap a t)
def gradeIso : cokernel boundary ≅ grade :=
  CategoryTheory.KernelBoundaryImageQuotient.imageIso
    a r f ar_zero rf_zero x ar_exact rf_exact t xt_zero xt_exact

@[reassoc (attr := simp)] theorem u_ι : u ≫ kernel.ι f = r := kernel.lift_ι _ _ _
@[reassoc] theorem boundary_ι : boundary ≫ kernel.ι f = x ≫ r := by
  rw [boundary, Category.assoc, u_ι]
theorem boundary_ne_zero : boundary ≠ 0 := by
  intro h
  have hcomp : (0 : Z ⟶ X) = x ≫ r := by
    simpa only [h, zero_comp] using boundary_ι
  have hb := ConcreteCategory.congr_hom hcomp (1 : ℤ)
  change (0 : ℤ × ZMod 6) = r.hom (x.hom (1 : ℤ)) at hb
  have hread : r.hom (x.hom (1 : ℤ)) = ((2, 0) : ℤ × ZMod 6) := by
    calc
      _ = r.hom ((2, 0) : ℤ × ℤ) :=
        congrArg (fun q : ℤ × ℤ => r.hom q) ((x_apply 1).trans (by norm_num))
      _ = _ := by simpa only [zero_smul] using r_apply ((2, 0) : ℤ × ℤ)
  have hz : (0 : ℤ) = 2 :=
    congrArg (fun q : ℤ × ZMod 6 => q.1) (hb.trans hread)
  exact (by decide : (0 : ℤ) ≠ 2) hz
theorem proper_kernel : f.hom (0, 1) ≠ 0 := by
  intro h
  have hread : f.hom ((0, 1) : ℤ × ZMod 6) = (2 : ZMod 6) :=
    (f_apply (0, 1)).trans (mul_one _)
  exact (by decide : (2 : ZMod 6) ≠ 0) (hread.symm.trans h)

private theorem boundary_firstRead_zero : boundary ≫ (kernel.ι f ≫ firstRead) = 0 := by
    rw [← Category.assoc, boundary_ι, Category.assoc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    change ℤ at n
    change firstRead.hom (r.hom (x.hom n)) = (0 : ZMod 2)
    have hr : (r.hom (x.hom n)).1 = (x.hom n).1 :=
      congrArg (fun q : ℤ × ZMod 6 => q.1) (r_apply (x.hom n))
    have hx : (x.hom n).1 = 2 * n :=
      congrArg (fun q : ℤ × ℤ => q.1) (x_apply n)
    calc
      _ = ((r.hom (x.hom n)).1 : ZMod 2) := firstRead_apply (r.hom (x.hom n))
      _ = ((2 * n : ℤ) : ZMod 2) := congrArg (fun k : ℤ => (k : ZMod 2)) (hr.trans hx)
      _ = 0 := by
        simp only [Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
def sourceRead : cokernel boundary ⟶ R₂ :=
  cokernel.desc boundary (kernel.ι f ≫ firstRead) (by exact boundary_firstRead_zero)
theorem sourceRead_π : cokernel.π boundary ≫ sourceRead = kernel.ι f ≫ firstRead :=
  cokernel.π_desc boundary (kernel.ι f ≫ firstRead) (by exact boundary_firstRead_zero)
def sourceClass : ↥(cokernel (C := ModuleCat.{0} ℤ) boundary) :=
  (cokernel.π boundary).hom (u.hom (1, 1))
def gradeClass : grade := gradeIso.hom.hom sourceClass
def gradeRead : grade ⟶ R₂ := gradeIso.inv ≫ sourceRead

theorem sourceClass_read : sourceRead.hom sourceClass = (1 : ZMod 2) := by
  have h := ConcreteCategory.congr_hom sourceRead_π (u.hom (1, 1))
  have hu := ConcreteCategory.congr_hom u_ι ((1, 1) : ℤ × ℤ)
  change sourceRead.hom sourceClass = firstRead.hom ((kernel.ι f).hom (u.hom (1, 1))) at h
  change (kernel.ι f).hom (u.hom (1, 1)) = r.hom ((1, 1) : ℤ × ℤ) at hu
  have hr : (r.hom ((1, 1) : ℤ × ℤ)).1 = (1 : ℤ) :=
    congrArg (fun q : ℤ × ZMod 6 => q.1) (r_apply (1, 1))
  have hread : firstRead.hom (r.hom ((1, 1) : ℤ × ℤ)) = (1 : ZMod 2) := by
    calc
      _ = ((r.hom ((1, 1) : ℤ × ℤ)).1 : ZMod 2) := firstRead_apply (r.hom (1, 1))
      _ = ((1 : ℤ) : ZMod 2) := congrArg (fun k : ℤ => (k : ZMod 2)) hr
      _ = (1 : ZMod 2) := Int.cast_one
  exact h.trans ((congrArg (fun q : ℤ × ZMod 6 => firstRead.hom q) hu).trans hread)
theorem gradeClass_read : gradeRead.hom gradeClass = (1 : ZMod 2) := by
  have h := ConcreteCategory.congr_hom gradeIso.hom_inv_id sourceClass
  change gradeIso.inv.hom (gradeIso.hom.hom sourceClass) = sourceClass at h
  exact (congrArg sourceRead.hom h).trans sourceClass_read
theorem gradeClass_ne_zero : gradeClass ≠ 0 := by
  intro h
  have hh := gradeClass_read
  rw [h, map_zero] at hh
  exact (by decide : (0 : ZMod 2) ≠ 1) hh

abbrev sequence (n : ℤ) := CategoryTheory.KernelCompositeBoundaryQuotient.sequence f (g n) boundary
def gradeComparison (n : ℤ) : grade ⟶ (sequence n).X₂ := gradeIso.inv ≫ (sequence n).f
def gradedSequence (n : ℤ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (gradeComparison n)
    ((sequence n).g ≫ (obstructionImageIso f (g n)).hom) (by
      simp only [gradeComparison, Category.assoc, (sequence n).zero_assoc, zero_comp, comp_zero])
def gradedSequenceIso (n : ℤ) : gradedSequence n ≅ sequence n :=
  ShortComplex.isoMk gradeIso.symm (Iso.refl _) (obstructionImageIso f (g n)).symm
    (by simp only [gradedSequence, gradeComparison, Iso.symm_hom, Iso.refl_hom, Category.comp_id])
    (by simp only [gradedSequence, Iso.symm_hom, Iso.refl_hom,
      Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
theorem gradedSequence_shortExact (n : ℤ) : (gradedSequence n).ShortExact :=
  ShortComplex.shortExact_of_iso (gradedSequenceIso n).symm
    (sequence_shortExact f (g n) boundary)

@[reassoc] theorem gradedSequence_π_g_ι (n : ℤ) :
    cokernel.π (boundary ≫ inclusion f (g n)) ≫ (gradedSequence n).g ≫
      image.ι (connecting f (g n)) = connecting f (g n) := by
  dsimp only [gradedSequence]
  simp only [Category.assoc, obstructionImageIso_hom_ι]
  exact sequence_π_g_obstructionInclusion f (g n) boundary

theorem fg_three_zero : f ≫ g 3 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ℤ × ZMod 6 at z
  change (g 3).hom (f.hom z) = (0 : ZMod 6)
  have hcast : ((3 : ℤ) : ZMod 6) = (3 : ZMod 6) := by decide
  calc
    _ = ((3 : ℤ) : ZMod 6) * f.hom z := g_apply 3 (f.hom z)
    _ = (3 : ZMod 6) * f.hom z := congrArg (fun i : ZMod 6 => i * f.hom z) hcast
    _ = (3 : ZMod 6) * ((2 : ZMod 6) * z.2) :=
      congrArg (fun q : ZMod 6 => (3 : ZMod 6) * q) (f_apply z)
    _ = (3 * 2 : ZMod 6) * z.2 := (mul_assoc _ _ _).symm
    _ = 0 := by rw [show (3 * 2 : ZMod 6) = 0 by decide, zero_mul]
def compositeLift : X ⟶ kernel (f ≫ g 3) :=
  kernel.lift (f ≫ g 3) (𝟙 X) (by rw [fg_three_zero, comp_zero])
def compositeWitness : ↥(kernel (C := ModuleCat.{0} ℤ) (f ≫ g 3)) :=
  compositeLift.hom rawWitness
@[reassoc] theorem compositeLift_ι : compositeLift ≫ kernel.ι (f ≫ g 3) = 𝟙 X :=
  kernel.lift_ι _ _ _

theorem restrictedConnecting_read : (kernel.ι (g 3)).hom
    ((connecting f (g 3)).hom compositeWitness) = (2 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom (connecting_ι f (g 3)) compositeWitness
  have hi := ConcreteCategory.congr_hom compositeLift_ι rawWitness
  change (kernel.ι (f ≫ g 3)).hom compositeWitness = rawWitness at hi
  change (kernel.ι (g 3)).hom ((connecting f (g 3)).hom compositeWitness) =
    f.hom ((kernel.ι (f ≫ g 3)).hom compositeWitness) at h
  exact h.trans ((congrArg f.hom hi).trans (by norm_num [rawWitness, f_apply]))
theorem restrictedConnecting_ne_zero : connecting f (g 3) ≠ 0 := by
  intro h
  have hvalue := ConcreteCategory.congr_hom h compositeWitness
  change (connecting f (g 3)).hom compositeWitness =
    (0 : ↥(kernel (C := ModuleCat.{0} ℤ) (g 3))) at hvalue
  have hread : (kernel.ι (g 3)).hom ((connecting f (g 3)).hom compositeWitness) =
      (0 : ZMod 6) :=
    (congrArg (fun q : ↥(kernel (C := ModuleCat.{0} ℤ) (g 3)) =>
      (kernel.ι (g 3)).hom q) hvalue).trans (kernel.ι (g 3)).hom.map_zero
  exact (by decide : (0 : ZMod 6) ≠ 2) (hread.symm.trans restrictedConnecting_read)

def obstructionClass : ↥(cokernel (C := ModuleCat.{0} ℤ) (inclusion f (g 3))) :=
  (cokernel.π (inclusion f (g 3))).hom compositeWitness
def imageClass : ↥(image (C := ModuleCat.{0} ℤ) (connecting f (g 3))) :=
  (obstructionImageIso f (g 3)).hom.hom obstructionClass
theorem imageClass_read : (kernel.ι (g 3)).hom
    ((image.ι (connecting f (g 3))).hom imageClass) = (2 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom (obstructionImageIso_hom_ι f (g 3)) obstructionClass
  have hp := ConcreteCategory.congr_hom (π_obstructionInclusion f (g 3)) compositeWitness
  change (image.ι (connecting f (g 3))).hom imageClass =
    (obstructionInclusion f (g 3)).hom obstructionClass at h
  change (obstructionInclusion f (g 3)).hom obstructionClass =
    (connecting f (g 3)).hom compositeWitness at hp
  exact (congrArg (kernel.ι (g 3)).hom (h.trans hp)).trans restrictedConnecting_read
theorem imageClass_ne_zero : imageClass ≠ 0 := by
  intro h
  have hh := imageClass_read
  rw [h, map_zero, map_zero] at hh
  exact (by decide : (0 : ZMod 6) ≠ 2) hh

def middleClass : (sequence 3).X₂ :=
  (cokernel.π (boundary ≫ inclusion f (g 3))).hom compositeWitness
theorem gradedSequence_three_read : (kernel.ι (g 3)).hom
    ((image.ι (connecting f (g 3))).hom ((gradedSequence 3).g.hom middleClass)) =
      (2 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom (gradedSequence_π_g_ι 3) compositeWitness
  change (image.ι (connecting f (g 3))).hom ((gradedSequence 3).g.hom middleClass) =
    (connecting f (g 3)).hom compositeWitness at h
  exact (congrArg (kernel.ι (g 3)).hom h).trans restrictedConnecting_read

theorem comparison_three_not_isIso : ¬ IsIso (gradeComparison 3) := by
  intro h
  letI : IsIso (gradeComparison 3) := h
  have he : gradeIso.hom ≫ gradeComparison 3 = (sequence 3).f := by
    rw [gradeComparison, Iso.hom_inv_id_assoc]
  have hs : IsIso (sequence 3).f := by rw [← he]; infer_instance
  exact restrictedConnecting_ne_zero ((sequence_f_isIso_iff f (g 3) boundary).1 hs)

theorem five_squared : g 5 ≫ g 5 = 𝟙 Y := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ZMod 6 at z
  change (g 5).hom ((g 5).hom z) = z
  have hcast : ((5 : ℤ) : ZMod 6) = (5 : ZMod 6) := by decide
  have hfive (q : ZMod 6) : (g 5).hom q = (5 : ZMod 6) * q :=
    (g_apply 5 q).trans (congrArg (fun i : ZMod 6 => i * q) hcast)
  calc
    _ = (5 : ZMod 6) * ((g 5).hom z) := hfive ((g 5).hom z)
    _ = (5 : ZMod 6) * ((5 : ZMod 6) * z) :=
      congrArg (fun q : ZMod 6 => (5 : ZMod 6) * q) (hfive z)
    _ = (5 * 5 : ZMod 6) * z := (mul_assoc _ _ _).symm
    _ = z := by rw [show (5 * 5 : ZMod 6) = 1 by decide, one_mul]
def fiveIso : Y ≅ Y where
  hom := g 5
  inv := g 5
  hom_inv_id := five_squared
  inv_hom_id := five_squared
instance five_isIso : IsIso (g 5) := by change IsIso fiveIso.hom; infer_instance
theorem five_not_identity : g 5 ≠ 𝟙 Y := by
  intro h
  have hh := ConcreteCategory.congr_hom h (1 : ZMod 6)
  change (g 5).hom (1 : ZMod 6) = (1 : ZMod 6) at hh
  have hread : (g 5).hom (1 : ZMod 6) = (5 : ZMod 6) :=
    (g_apply 5 1).trans (by decide)
  exact (by decide : (5 : ZMod 6) ≠ 1) (hread.symm.trans hh)
theorem restrictedConnecting_five_zero : connecting f (g 5) = 0 := by
  apply (connecting_eq_zero_iff f (g 5)).2
  apply (cancel_mono (g 5)).1
  rw [Category.assoc, kernel.condition, zero_comp]
instance comparison_five_isIso : IsIso (gradeComparison 5) := by
  letI : IsIso (sequence 5).f := (sequence_f_isIso_iff f (g 5) boundary).2
    restrictedConnecting_five_zero
  dsimp only [gradeComparison]
  infer_instance

theorem comparison_five_class_ne_zero : (gradeComparison 5).hom gradeClass ≠ 0 := by
  have hi : Function.Injective (gradeComparison 5).hom :=
    (ModuleCat.mono_iff_injective (gradeComparison 5)).mp inferInstance
  intro h
  exact gradeClass_ne_zero (hi (h.trans (gradeComparison 5).hom.map_zero.symm))

end KernelBoundaryIntegerResidueTests
