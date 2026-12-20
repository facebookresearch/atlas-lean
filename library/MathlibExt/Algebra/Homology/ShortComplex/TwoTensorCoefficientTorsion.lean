/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorAdditiveHomotopy
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Two-torsion coefficient defects of the wedge-kernel sequence

An arbitrary additive functor to a module category preserves the three
two-homotopy identities. The kernel of its first map and the cokernel of
its last map are killed by two. The same holds for the native middle
homology. These statements use the displayed maps, without an exactness
assumption on the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uS vS

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]
  (S : Type uS) [CommRing S]
  (F : ModuleCat.{max uR uM} R ⥤ ModuleCat.{vS} S) [F.Additive]

/-- The coefficient symmetrizer after the first map doubles the original coefficient element.

\(F(\sigma_M)F(i_M)(x)=2x\).

Source: derived here. -/
theorem mappedKernelTwo_first (x : ((twoTensorKernelComplex R M).map F).X₁) :
    (twoTensorKernelHomotopy_map R M F).h₁ (((twoTensorKernelComplex R M).map F).f x) =
      (2 : S) • x := by
  have h := (twoTensorKernelHomotopy_map R M F).comm₁
  simp only [two_nsmul, ShortComplex.add_τ₁, ShortComplex.id_τ₁,
    ShortComplex.zero_τ₁, add_zero] at h
  have e := congrArg
    (fun g : ((twoTensorKernelComplex R M).map F).X₁ ⟶
      ((twoTensorKernelComplex R M).map F).X₁ => g x) h
  change x + x = (twoTensorKernelHomotopy_map R M F).h₁
    (((twoTensorKernelComplex R M).map F).f x) at e
  simpa only [two_smul] using e.symm

/-- The two coefficient homotopy composites add to twice the middle element.

\(F(\delta_M)F(\mu_M)(x)+F(i_M)F(\sigma_M)(x)=2x\).

Source: derived here. -/
theorem mappedKernelTwo_middle (x : ((twoTensorKernelComplex R M).map F).X₂) :
    (twoTensorKernelHomotopy_map R M F).h₂ (((twoTensorKernelComplex R M).map F).g x) +
      ((twoTensorKernelComplex R M).map F).f
        ((twoTensorKernelHomotopy_map R M F).h₁ x) = (2 : S) • x := by
  have h := (twoTensorKernelHomotopy_map R M F).comm₂
  simp only [two_nsmul, ShortComplex.add_τ₂, ShortComplex.id_τ₂,
    ShortComplex.zero_τ₂, add_zero] at h
  have e := congrArg
    (fun g : ((twoTensorKernelComplex R M).map F).X₂ ⟶
      ((twoTensorKernelComplex R M).map F).X₂ => g x) h
  change x + x = (twoTensorKernelHomotopy_map R M F).h₂
      (((twoTensorKernelComplex R M).map F).g x) +
    ((twoTensorKernelComplex R M).map F).f
      ((twoTensorKernelHomotopy_map R M F).h₁ x) at e
  simpa only [two_smul] using e.symm

/-- The coefficient wedge map after its homotopy section doubles the final element.

\(F(\mu_M)F(\delta_M)(x)=2x\).

Source: derived here. -/
theorem mappedKernelTwo_last (x : ((twoTensorKernelComplex R M).map F).X₃) :
    ((twoTensorKernelComplex R M).map F).g ((twoTensorKernelHomotopy_map R M F).h₂ x) =
      (2 : S) • x := by
  have h := (twoTensorKernelHomotopy_map R M F).comm₃
  simp only [two_nsmul, ShortComplex.add_τ₃, ShortComplex.id_τ₃,
    ShortComplex.zero_τ₃, zero_add, add_zero] at h
  have e := congrArg
    (fun g : ((twoTensorKernelComplex R M).map F).X₃ ⟶
      ((twoTensorKernelComplex R M).map F).X₃ => g x) h
  change x + x = ((twoTensorKernelComplex R M).map F).g
    ((twoTensorKernelHomotopy_map R M F).h₂ x) at e
  simpa only [two_smul] using e.symm

/-- The actual coefficient kernel of the first map is annihilated by two.

\(F(i_M)(x)=0\Longrightarrow2x=0\).

Source: derived here. -/
theorem mappedKernel_first_two_torsion
    (x : ((twoTensorKernelComplex R M).map F).X₁)
    (hx : ((twoTensorKernelComplex R M).map F).f x = 0) : (2 : S) • x = 0 := by
  have h := mappedKernelTwo_first R M S F x
  change (twoTensorKernelHomotopy_map R M F).h₁.hom
    (((twoTensorKernelComplex R M).map F).f x) = (2 : S) • x at h
  rw [hx, map_zero] at h
  exact h.symm

/-- The class of every final coefficient element is two-torsion in the actual cokernel.

\(2[x]=0\text{ in }\operatorname{coker}F(\mu_M)\).

Source: derived here. -/
theorem mappedKernel_last_cokernel_two_torsion
    (x : ((twoTensorKernelComplex R M).map F).X₃) :
    (2 : S) • (LinearMap.range ((twoTensorKernelComplex R M).map F).g.hom).mkQ x = 0 := by
  have h := mappedKernelTwo_last R M S F x
  have e := congrArg (LinearMap.range ((twoTensorKernelComplex R M).map F).g.hom).mkQ h
  have hz : (LinearMap.range ((twoTensorKernelComplex R M).map F).g.hom).mkQ
      (((twoTensorKernelComplex R M).map F).g
        ((twoTensorKernelHomotopy_map R M F).h₂ x)) = 0 := by
    exact Submodule.Quotient.mk_eq_zero.mpr ⟨_, rfl⟩
  rw [hz, map_smul] at e
  exact e.symm

/-- Every middle homology class of the mapped native complex is killed by two.

\(2h=0\quad(h\in H(F(K_M)))\).

Source: derived here. -/
theorem mappedKernel_homology_two_torsion
    [((twoTensorKernelComplex R M).map F).HasHomology]
    (x : ((twoTensorKernelComplex R M).map F).homology) : (2 : S) • x = 0 := by
  have h := mappedKernelHomology_two_id_eq_zero R M F
  rw [two_nsmul] at h
  have e := congrArg
    (fun g : ((twoTensorKernelComplex R M).map F).homology ⟶
      ((twoTensorKernelComplex R M).map F).homology => g x) h
  change x + x = 0 at e
  simpa only [two_smul] using e

end exteriorPower
