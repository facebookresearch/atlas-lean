/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Gaussian network stretching free energy -/

namespace WantedExt.Biology.Biochemistry

open scoped BigOperators

/-- Gaussian stretching energies at positive Boltzmann constant `k` and absolute temperature
`T`. Each stretch vector has three strictly positive real principal stretches. The two models
measure these stretches from different reference states.

For the dry unstressed reference, `N > 0` is the effective chain density per unit dry volume.
The volume ratio `J` (the determinant of the deformation gradient) is the product of the
three principal stretches. The affine stretching energy per unit dry volume is
`W(N, λ) = (N * k * T / 2) * (∑ᵢ λᵢ^2 - 3 - 2 * log J)`. At every positive volume ratio `J`,
setting all three stretches to `J^(1/3)` gives
`W(N, λ) = (3 / 2) * N * k * T * (J^(2/3) - 1 - (2 / 3) * log J)`.

For the preparation reference of a monodisperse network, `ν > 0` is the strand number
concentration and the perfect phantom model has junction functionality `f > 2`. The affine
modulus is `Gaff = k * T * ν` and the perfect phantom modulus is
`Gph = k * T * ν * (1 - 2 / f)`. Using either modulus `G`, the corresponding elastic free
energy density is `G * ∑ᵢ ((λᵢ^2 - 1) / 2)` for stretches from the preparation state.
The positivity assumptions on `k` and `T` are physical domain conditions; the equations do
not use their proofs.

Sources: W. Hong, X. Zhao, J. Zhou, and Z. Suo, “A theory of coupled diffusion and large
deformation in polymeric gels”, *Journal of the Mechanics and Physics of Solids* 56(5) (2008),
1779–1793, Section 3, Eq. (21), https://doi.org/10.1016/j.jmps.2007.11.010 (not read; unverified);
S. Kolle et al., *Scientific Reports* 12 (2022), 11799, “Applying Flory–Rehner theory to PDMS gel
swelling”, https://doi.org/10.1038/s41598-022-15553-4 (not read; unverified);
S. Panyukov, *Polymers* 12(4) (2020), 767,
Section 2, Eqs. (1) and (4), and Section 2.4, Eq. (23), https://doi.org/10.3390/polym12040767
(not read; unverified). -/
public def_wanted gaussianNetworkStretchingFreeEnergy (k T : ℝ) (_hk : 0 < k) (_hT : 0 < T) :
    let Positive := {x : ℝ // 0 < x}
    let Stretches := {stretch : Fin 3 → ℝ // ∀ i, 0 < stretch i}
    let Functionality := {f : ℝ // 2 < f}
    { model : (Positive → Stretches → ℝ) × (Positive → ℝ) × (Positive → Functionality → ℝ) ×
        (Positive → Stretches → ℝ) × (Positive → Functionality → Stretches → ℝ) //
      let (W, Gaff, Gph, Faff, Fph) := model
      (∀ (N : Positive) (stretch : Stretches),
        let J := ∏ i, stretch.val i
        W N stretch = N.val * k * T / 2 * ((∑ i, stretch.val i ^ 2) - 3 - 2 * Real.log J)) ∧
      (∀ (N J : Positive),
        let stretch : Stretches :=
          ⟨fun _ ↦ J.val ^ (1 / 3 : ℝ), fun _ ↦ Real.rpow_pos_of_pos J.property _⟩
        W N stretch =
          3 / 2 * N.val * k * T * (J.val ^ (2 / 3 : ℝ) - 1 - 2 / 3 * Real.log J.val)) ∧
      (∀ ν : Positive, Gaff ν = k * T * ν.val ∧
        ∀ stretch : Stretches, Faff ν stretch = Gaff ν * (∑ i, (stretch.val i ^ 2 - 1) / 2)) ∧
      (∀ (ν : Positive) (f : Functionality), Gph ν f = k * T * ν.val * (1 - 2 / f.val) ∧
        ∀ stretch : Stretches, Fph ν f stretch = Gph ν f * (∑ i, (stretch.val i ^ 2 - 1) / 2)) }

end WantedExt.Biology.Biochemistry
