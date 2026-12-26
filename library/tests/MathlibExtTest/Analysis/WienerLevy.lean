/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import MathlibExt.Analysis.WienerLevy

/-!
# Tests for the Wiener–Lévy theorem

* The first Fourier character `e₁` lies in the Wiener algebra.
* With the entire function `exp` and `U = ℂ`, the theorem gives `exp ∘ e₁` in the
  Wiener algebra.
* With `z ↦ z⁻¹` on the open set `{z | z ≠ 0}`, which contains the range of the
  nowhere-zero `e₁`, it gives `1 / e₁` in the Wiener algebra (Wiener's `1/f`
  theorem as a special case).
* Applying the theorem twice, first with `z ↦ 2 + z` and then with the principal
  logarithm on the slit plane, gives `log (2 + e₁)` in the Wiener algebra.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.WienerLevy

open MathlibExt.Analysis.WienerLevyWanted.Analysis.WienerLevy

variable {T : ℝ} [Fact (0 < T)]

/-- The first Fourier character lies in the Wiener algebra. -/
theorem fourier_one_mem : InWienerAlgebra (AddCircle.fourier 1 : C(AddCircle T, ℂ)) := by
  change Summable (AddCircle.fourierCoeff (AddCircle.fourier 1 : C(AddCircle T, ℂ)))
  rw [AddCircle.fourierCoeff_fourier]
  apply summable_of_ne_finset_zero (s := {1})
  intro b hb
  exact Pi.single_eq_of_ne (M := fun _ : ℤ => ℂ) (fun h => hb (Finset.mem_singleton.mpr h)) 1

omit [Fact (0 < T)] in
/-- The first Fourier character has modulus `1`. -/
theorem norm_fourier_one (x : AddCircle T) : ‖(AddCircle.fourier 1 x : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

/-- **Entire case.** `exp ∘ e₁` lies in the Wiener algebra. -/
theorem exp_comp_fourier_one :
    ∃ g : C(AddCircle T, ℂ),
      (∀ x, g x = Complex.exp (AddCircle.fourier 1 x)) ∧ InWienerAlgebra g :=
  wiener_levy_analytic_calculus (AddCircle.fourier 1) Complex.exp Set.univ fourier_one_mem isOpen_univ
    (Set.subset_univ _) fun z _ => Complex.differentiable_exp.analyticAt z

/-- **Inverse case.** `1 / e₁` lies in the Wiener algebra. -/
theorem inv_comp_fourier_one :
    ∃ g : C(AddCircle T, ℂ),
      (∀ x, g x = (AddCircle.fourier 1 x)⁻¹) ∧ InWienerAlgebra g := by
  refine wiener_levy_analytic_calculus (AddCircle.fourier 1) (fun z => z⁻¹) {z | z ≠ 0} fourier_one_mem
    isOpen_ne ?_ (differentiableOn_inv.analyticOnNhd isOpen_ne)
  rintro _ ⟨x, rfl⟩
  change (AddCircle.fourier 1 x : ℂ) ≠ 0
  rw [← norm_ne_zero_iff, norm_fourier_one]
  exact one_ne_zero

/-- **Logarithm case.** `log (2 + e₁)` lies in the Wiener algebra: the theorem
first gives `2 + e₁`, whose range lies in the right half-plane, and then the
principal logarithm, analytic on the slit plane. -/
theorem log_two_add_fourier_one :
    ∃ g : C(AddCircle T, ℂ),
      (∀ x, g x = Complex.log (2 + AddCircle.fourier 1 x)) ∧ InWienerAlgebra g := by
  obtain ⟨h, hh, hhmem⟩ := wiener_levy_analytic_calculus (T := T) (AddCircle.fourier 1) (fun z => 2 + z) Set.univ
    fourier_one_mem isOpen_univ (Set.subset_univ _)
    fun z _ => ((differentiable_const _).add differentiable_id).analyticAt z
  have hrange : Set.range h ⊆ Complex.slitPlane := by
    rintro _ ⟨x, rfl⟩
    rw [hh, Complex.mem_slitPlane_iff]
    left
    have hre : -1 ≤ (AddCircle.fourier 1 x : ℂ).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_fourier_one x).le)).1
    rw [Complex.add_re, Complex.re_ofNat]
    linarith
  obtain ⟨g, hg, hgmem⟩ := wiener_levy_analytic_calculus h Complex.log Complex.slitPlane hhmem
    Complex.isOpen_slitPlane hrange fun z hz => analyticAt_clog hz
  exact ⟨g, fun x => by rw [hg, hh], hgmem⟩

end MathlibExtTest.Analysis.WienerLevy
