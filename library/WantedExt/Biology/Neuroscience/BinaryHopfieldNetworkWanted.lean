/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.EnergyBased.Hopfield

/-! # Binary Hopfield associative memory network and energy -/

namespace WantedExt.Biology.Neuroscience.BinaryHopfieldNetworkWanted

open scoped BigOperators

/-- A binary Hopfield network on `N ≥ 1` sites. For arbitrary real weights `W` and
thresholds `θ`, its states have spins `sᵢ ∈ {-1, 1}`. The local field at site `i` is
`hᵢ = ∑ⱼ Wᵢⱼ sⱼ - θᵢ`, and the energy is
`E = -(1 / 2) ∑ᵢ ∑ⱼ Wᵢⱼ sᵢ sⱼ + ∑ᵢ θᵢ sᵢ`. The sums include the diagonal.
Updating one site sets its spin to `+1` for positive field and `-1` for negative field,
and retains its spin at a tie. A fixed point has `hᵢ sᵢ ≥ 0` at every site; a strict fixed
point has `hᵢ sᵢ > 0` at every site.

For `p` strictly positive and `p` spin patterns `ξ`, Hebbian storage gives threshold zero
and the symmetric matrix with `Wᵢᵢ = 0` and `Wᵢⱼ = (∑μ ξμᵢ ξμⱼ) / N` for `i ≠ j`.
The bound `1 ≤ p` is the page's; the formula needs no such bound.

The sources do not prove the following correspondence, obtained by substituting
`sᵢ = 2 vᵢ - 1`: when `W` is symmetric with zero diagonal, this bijection conjugates the
single-site updates and identifies the local fields after subtracting the Boolean thresholds.
The Boolean weights are `Tᵢⱼ = 2 Wᵢⱼ` and the Boolean thresholds are `Uᵢ = θᵢ + ∑ⱼ≠ᵢ Wᵢⱼ`.
The spin energy is twice the Boolean threshold energy plus a constant independent of the state.
The positivity hypothesis on `N` excludes empty networks and zero normalization; the
formulas can be written without its proof because real division in Lean is total.

Sources: J. J. Hopfield, “Neural networks and physical systems with emergent collective
computational abilities”, *PNAS* 79(8) (1982), 2554–2558, Eqs. (1), (2) and (7), for the
Boolean dynamics, associative construction and energy, https://doi.org/10.1073/pnas.79.8.2554;
J. Hertz, A. Krogh and R. G. Palmer, *Introduction to the Theory of Neural Computation* (1991),
Ch. 2, §§2.1–2.2, for the spin formulation and normalized Hebbian rule as reported in
E. Orhan, “The Hopfield Model” (2014), §1, Eqs. (1) and (3). The general weights and
thresholds, and the tie-retention convention, are as specified here. -/
public def_wanted binaryHopfieldNetworkAndEnergy (N : ℕ) (_hN : 1 ≤ N) :
    let Spin := {x : ℝ // x = -1 ∨ x = 1}
    let State := Fin N → Spin
    let Weights := Fin N → Fin N → ℝ
    let Thresholds := Fin N → ℝ
    { model : ((Fin N → Bool) ≃ State) × (Weights → Thresholds → State → Fin N → ℝ) ×
        (Weights → Thresholds → State → ℝ) × (Weights → Thresholds → Fin N → State → State) ×
        (Weights → Thresholds → State → Prop) × (Weights → Thresholds → State → Prop) ×
        ((p : ℕ) → (_hp : 1 ≤ p) → (Fin p → State) → Weights × Thresholds) //
      let (encode, h, E, step, fixed, strictFixed, store) := model
      (∀ v i, (encode v i).val = 2 * (v i).toNat - 1) ∧
      (∀ W θ s,
        (∀ i, h W θ s i = (∑ j, W i j * (s j).val) - θ i) ∧
        E W θ s = -(1 / 2) * (∑ i, ∑ j, W i j * (s i).val * (s j).val) +
          ∑ i, θ i * (s i).val) ∧
      (∀ W θ i s, step W θ i s = Function.update s i
        (if 0 < h W θ s i then ⟨1, Or.inr rfl⟩
         else if h W θ s i < 0 then ⟨-1, Or.inl rfl⟩ else s i)) ∧
      (∀ W θ s, (fixed W θ s ↔ ∀ i, 0 ≤ h W θ s i * (s i).val) ∧
        (strictFixed W θ s ↔ ∀ i, 0 < h W θ s i * (s i).val)) ∧
      (∀ p hp ξ,
        let (W, θ) := store p hp ξ
        θ = 0 ∧ (∀ i, W i i = 0) ∧
          (∀ i j, i ≠ j → W i j = (∑ μ, (ξ μ i).val * (ξ μ j).val) / N) ∧
          (∀ i j, W i j = W j i)) ∧
      (∀ W θ, (∀ i, W i i = 0) → (∀ i j, W i j = W j i) →
        let T : Weights := fun i j ↦ 2 * W i j
        let U : Thresholds := fun i ↦ θ i + ∑ j ∈ Finset.univ.erase i, W i j
        ∃ c : ℝ, ∀ v,
          (∀ i, h W θ (encode v) i = Cslib.MachineLearning.Hopfield.localField T v i - U i ∧
            step W θ i (encode v) = encode (Cslib.MachineLearning.Hopfield.step T U i v)) ∧
          E W θ (encode v) = 2 * Cslib.MachineLearning.Hopfield.energyWithThreshold T U v + c) }

end WantedExt.Biology.Neuroscience.BinaryHopfieldNetworkWanted
