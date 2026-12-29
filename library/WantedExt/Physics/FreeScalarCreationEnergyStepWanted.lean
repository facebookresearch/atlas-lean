/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Physics.OccupationKets
public import PhyslibExt.QuantumMechanics.FreeScalarField.PeriodicBox

/-! # Energy shift under creation in a periodic box -/

namespace WantedExt.Physics

open Classical in
/-- For positive side length `L` and mass `m`, retain the momenta `2πj/L` indexed by a
nonempty finite set `J` of integer triples closed under negation. On finite complex
superpositions of occupation kets, let `H₀` sum the number operators weighted by
`ω k = √(m² + ‖k‖²)`, with no vacuum term. For each retained `q`, the commutator of `H₀`
with creation at `q` equals `ω q` times that creator. Acting on any nonzero eigenvector
of `H₀` of eigenvalue `E : ℂ`, the creator gives a nonzero eigenvector of eigenvalue
`E + ω q`.

Source: [David Tong, *Quantum Field Theory* (§2.1.1, (2.87)–(2.92); §2.4,
(2.116)–(2.118))][tongQFTFreeFields] for the oscillator step and field commutator;
[Michael Dine, *Free Scalar Fields and Homework Set 1* (§1, text after (4),
Eq. (7))][dineFreeScalar]
for the box number operators and weights before vacuum subtraction. These sources do not
prove nonvanishing for arbitrary finite superpositions in this truncated set of modes. -/
theorem_wanted freeScalar_creationEnergyStep (L m : ℝ) (hL : 0 < L) (hm : 0 < m)
    (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty) (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J) :
    let momentum : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) :=
      fun j => WithLp.toLp 2 (fun i => 2 * Real.pi * (j i : ℝ) / L)
    let K := momentum '' (J : Set (Fin 3 → ℤ))
    letI : Fintype K := (J.finite_toSet.image momentum).fintype
    letI : Nonempty K := (hJ.to_set.image momentum).to_subtype
    let ω := (periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.1
    let ladders := MathlibExt.Physics.occupationKets_ladderMaps K
    let operators := ladders.choose_spec.2.choose_spec.2.2.2.2.exists.choose
    let creation := operators.1
    let number := operators.2.2
    let H₀ := ∑ k : K, (ω k : ℂ) • number k
    ∀ q : K,
      H₀.comp (creation q) - (creation q).comp H₀ = (ω q : ℂ) • creation q ∧
      ∀ (v : (K → ℕ) →₀ ℂ) (E : ℂ), v ≠ 0 → H₀ v = E • v →
        creation q v ≠ 0 ∧ H₀ (creation q v) = (E + ω q) • creation q v

end WantedExt.Physics
