/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Molecular Coulomb Hamiltonian

In atomic units both the electrons and the point nuclei move. A single position array lets
us vary just one particle in each Laplacian and describe all collisions by noninjectivity.
Spins are separate discrete arguments, held fixed in every derivative. We specify a formal
nonrelativistic differential expression, not an operator domain or self-adjoint realization.

## References

The references and locators are from the roadmap page *Molecular Coulomb Hamiltonian*.

* [Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*
  (§2, Eqs. (1)–(2)) (not read; unverified)][cao2019quantumchemistryv2].
* [K. Szalewicz et al., *Advanced Molecular Science: Electronic Structure Theory*
  (§III.A, pp. 13–15) (not read; unverified)][szalewicz2017advanced].
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.QuantumChemistry.MolecularCoulomb

open Filter Laplacian MeasureTheory Sum
open scoped Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Spatial configuration of `N` electrons (left labels) and `M` nuclei (right labels)
in Euclidean three-space. The array type also allows an empty species. -/
abbrev Positions (N M : ℕ) := (Fin N ⊕ Fin M) → ℝ³

/-- A complex amplitude for `N ≥ 1` electrons and `M ≥ 1` nuclei, with two spin values per
electron. Exchanging two distinct electrons
in both the position and spin arguments negates the amplitude. There are no nuclear spin
variables or nuclear exchange constraints.

Source: [K. Szalewicz et al., *Advanced Molecular Science: Electronic Structure Theory*
(§III.A, pp. 13–15) (not read; unverified)][szalewicz2017advanced]. -/
structure WaveFunction (N M : ℕ) [NeZero N] [NeZero M] where
  /-- The amplitude at given positions and electron spins. -/
  amplitude : Positions N M → (Fin N → Fin 2) → ℂ
  /-- Antisymmetry under simultaneous transposition of spatial and spin labels. -/
  exchange : ∀ q s (i j : Fin N), i ≠ j →
    amplitude (q ∘ Equiv.swap (inl i) (inl j)) (s ∘ Equiv.swap i j) = -amplitude q s

variable {N M : ℕ} (Z : Fin M → ℕ+)

/-- Coulomb potential in atomic units for positive integral nuclear charges `Z`. The attractive
sum includes every electron–nucleus pair. Each repulsive sum counts an unordered pair once.
Division by zero gives a total extension, not a physical value at coincidence.

Source: [Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*
(§2, Eqs. (1)–(2)) (not read; unverified)][cao2019quantumchemistryv2]. -/
def potential (q : Positions N M) : ℝ :=
  -(∑ i, ∑ A, (Z A : ℝ) / dist (q (inl i)) (q (inr A))) +
    (∑ i, ∑ j ∈ Finset.Ioi i, 1 / dist (q (inl i)) (q (inl j))) +
    ∑ A, ∑ B ∈ Finset.Ioi A, (Z A : ℝ) * Z B / dist (q (inr A)) (q (inr B))

variable [NeZero N] [NeZero M] (mass : Fin M → {m : ℝ // 0 < m}) (ψ : WaveFunction N M)

/-- Molecular Coulomb Hamiltonian in atomic units applied to an antisymmetric wave function.
Each nuclear Laplacian has coefficient `-1 / (2 * mass A)` with masses in electron masses;
each electronic Laplacian has coefficient `-1 / 2`. All other positions and all spins stay
fixed. The potential multiplies the amplitude. The formal expression uses Mathlib's total
derivatives and division, with its physical interpretation away from collisions where the
indicated derivatives exist.

Source: [Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*
(§2, Eqs. (1)–(2)) (not read; unverified)][cao2019quantumchemistryv2]. -/
def hamiltonian (q : Positions N M) (s : Fin N → Fin 2) : ℂ :=
  -(∑ A, (Δ (fun x ↦ ψ.amplitude (Function.update q (inr A) x) s)) (q (inr A)) /
    (2 * ((mass A).val : ℂ))) -
    (∑ i, (Δ (fun x ↦ ψ.amplitude (Function.update q (inl i) x) s)) (q (inl i)) / 2) +
    potential Z q * ψ.amplitude q s

/-- The formal time-independent Schrödinger equation at real energy `E`, pointwise at all
collision-free configurations for every spin assignment. No normalization is imposed.

Source: [Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*
(§2, Eqs. (1)–(2)) (not read; unverified)][cao2019quantumchemistryv2]. -/
def schrodingerEquation (E : ℝ) : Prop :=
  ∀ q : Positions N M, Function.Injective q → ∀ s, hamiltonian Z mass ψ q s = E * ψ.amplitude q s

/-- Derived here: for any nonzero charge product, the magnitude of the pair interaction
tends to infinity as one position approaches the other through distinct points. -/
theorem pair_singularity {c : ℝ} (hc : c ≠ 0) (y : ℝ³) :
    Tendsto (fun x ↦ |c / dist x y|) (𝓝[≠] y) atTop := by
  simp only [abs_div, abs_of_nonneg dist_nonneg]
  simp only [dist_eq_norm, div_eq_mul_inv]
  exact Tendsto.const_mul_atTop (abs_pos.mpr hc)
    (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE y))

/-- Derived here: the union of electron–electron, electron–nucleus and nucleus–nucleus
coincidence sets has Lebesgue measure zero in the full position space. -/
theorem volume_collisions (N M : ℕ) :
    volume {q : Positions N M | ¬Function.Injective q} = 0 := by
  apply ae_iff.mp
  suffices h : ∀ᵐ q : Positions N M, ∀ i j, i ≠ j → q i ≠ q j by
    filter_upwards [h] with q hq i j hij using by_contra fun hne ↦ hq i j hne hij
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
  -- Each diagonal is a proper linear subspace: move just particle `i` away from zero.
  let S : Submodule ℝ (Positions N M) :=
    { carrier := {q | q i = q j}
      zero_mem' := rfl
      add_mem' := fun hx hy ↦ congrArg₂ (· + ·) hx hy
      smul_mem' := fun a _ hx ↦ congrArg (a • ·) hx }
  have hS : S ≠ ⊤ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : ℝ³)
    intro htop
    have ht : Function.update (0 : Positions N M) i v ∈ S := by simp [htop]
    change Function.update (0 : Positions N M) i v i =
      Function.update (0 : Positions N M) i v j at ht
    exact hv (by simpa [Ne.symm h] using ht)
  apply ae_iff.mpr
  simp only [h, Ne, not_false_eq_true, true_implies, not_not]
  exact Measure.addHaar_submodule volume S hS

end Domains.Chemistry.QuantumChemistry.MolecularCoulomb
