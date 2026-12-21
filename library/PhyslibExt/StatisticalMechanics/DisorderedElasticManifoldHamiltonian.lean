/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

/-!

# Disordered elastic manifold Hamiltonian

The finite-volume disordered elastic manifold Hamiltonian and its associated quantities.

## i. Overview

`WantedExt.StatisticalMechanics.finite_volume_disordered_elastic_manifold_hamiltonian` records,
for a finite integer box with a prescribed exterior-boundary displacement and a fixed pinning
potential, the elastic manifold Hamiltonian, its confined Dirichlet, free and periodic variants,
the partition function, free energy, Gibbs density and Gibbs measure, and the zero-temperature
equilibria, in the record `ElasticManifoldData`. The declarations keep the full names under which
they were stated with the wanted definition, so their pages stay linked.

## ii. Key results

- `WantedExt.StatisticalMechanics.finite_volume_disordered_elastic_manifold_hamiltonian` :
  the Hamiltonian and its associated quantities.

## iii. Table of contents

- A. The elastic manifold record and its defining formulas

## iv. References

- T. Giamarchi, *Disordered Elastic Media* (2009), §2.
- K. J. Wiese, *Theory and experiments for disordered elastic manifolds, depinning, avalanches,
  and sandpiles* (2022), §2.1.

-/

open MeasureTheory
open scoped BigOperators

namespace WantedExt.StatisticalMechanics

/-!

## A. The elastic manifold record and its defining formulas

-/

public structure ElasticManifoldData (Configuration Displacement : Type*)
    [MeasurableSpace Configuration] where
  hamiltonian : Configuration → ℝ
  confinedDirichlet : ℝ → Displacement → Configuration → ℝ
  confinedFree : ℝ → Displacement → Configuration → ℝ
  confinedPeriodic : ℝ → Displacement → Configuration → ℝ
  partitionFunction : ℝ
  freeEnergy : ℝ
  gibbsDensity : Configuration → ℝ
  gibbsMeasure : Measure Configuration
  zeroTemperatureEquilibria : Set Configuration

attribute [nolint docBlame] ElasticManifoldData ElasticManifoldData.hamiltonian
  ElasticManifoldData.confinedDirichlet ElasticManifoldData.confinedFree
  ElasticManifoldData.confinedPeriodic ElasticManifoldData.partitionFunction
  ElasticManifoldData.freeEnergy ElasticManifoldData.gibbsDensity
  ElasticManifoldData.gibbsMeasure ElasticManifoldData.zeroTemperatureEquilibria

/-- The finite-volume disordered elastic manifold Hamiltonian on a finite nonempty integer box
`Λ = ∏ i, [a i, b i]`, for positive dimensions `d` and `N`, stiffness `κ > 0`, inverse temperature
`β > 0`, and prescribed exterior-boundary displacement `η`, is
`H(u) = (κ / 2) * ∑ {x,y} ∈ E, ‖uη(x) - uη(y)‖₂² + ∑ x ∈ Λ, V(x,u(x))`.
Here `uη` extends the configuration by `η` on the exterior vertex boundary; `E` consists of
unordered nearest-neighbor edges meeting `Λ`, each counted once. Displacements are in
`EuclideanSpace ℝ (Fin N)`. The fixed potential is measurable, locally bounded in displacement,
and subquadratic in absolute value: for every site and `ε > 0`, eventually
`|V(x,z)| ≤ ε * ‖z‖₂²` as `‖z‖₂ → ∞`.

Adding `(m² / 2) * ∑ x ∈ Λ, ‖u(x) - w‖₂²`, for `m > 0`, defines the confined Dirichlet, free,
and periodic Hamiltonians. Free edges are the unordered nearest-neighbor edges wholly in `Λ`.
Periodic bonds are indexed by a site and a positive coordinate direction, with `b i + 1`
wrapped to `a i`; coincident bonds retain their multiplicity and self-bonds have zero energy.

The associated quantities are defined by
`Z = ∫ u, exp (-β * H(u)) ∂μ`, `F = -(1 / β) * log Z`, and
`ρ(u) = Z⁻¹ * exp (-β * H(u))`, where `μ` is product Euclidean Lebesgue measure.
The density defines the measure `μ.withDensity (ENNReal.ofReal ∘ ρ)`.
Zero-temperature equilibria are exactly the global minimizers of `H`.
These are defining formulas; integrability, probability normalization, and existence of a
minimizer are not included as defining conditions.

Sources: T. Giamarchi, "Disordered Elastic Media", *Encyclopedia of Complexity and Systems Science*
(2009), pp. 2019–2038, §2, https://doi.org/10.1007/978-0-387-30440-3_127;
K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches,
and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §2.1,
https://doi.org/10.1088/1361-6633/ac4648. -/
@[nolint unusedArguments defsWithUnderscore]
public noncomputable def finite_volume_disordered_elastic_manifold_hamiltonian
    (d N : ℕ) (hd : 0 < d) (hN : 0 < N)
    (a b : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) (hΛ : Λ.Nonempty)
    (hbox : ∀ x : Fin d → ℤ, x ∈ Λ ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i)
    (boundary : Finset (Fin d → ℤ))
    (hboundary : ∀ y : Fin d → ℤ, y ∈ boundary ↔
      y ∉ Λ ∧ ∃ x ∈ Λ, (∑ i, |x i - y i|) = 1)
    (edges : Finset (Sym2 (Fin d → ℤ)))
    (hedges : ∀ x y : Fin d → ℤ, s(x, y) ∈ edges ↔
      (x ∈ Λ ∨ y ∈ Λ) ∧ x ∈ Λ ∪ boundary ∧ y ∈ Λ ∪ boundary ∧
        (∑ i, |x i - y i|) = 1)
    (κ β : ℝ) (hκ : 0 < κ) (hβ : 0 < β)
    (η : boundary → EuclideanSpace ℝ (Fin N))
    (V : Λ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hV : Measurable (fun p : Λ × EuclideanSpace ℝ (Fin N) => V p.1 p.2))
    (hlocal : ∀ (x : Λ) (z : EuclideanSpace ℝ (Fin N)),
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ t : EuclideanSpace ℝ (Fin N),
        ‖t - z‖ < r → |V x t| ≤ C)
    (hsubquadratic : ∀ (x : Λ) (ε : ℝ), 0 < ε →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ z : EuclideanSpace ℝ (Fin N),
        R ≤ ‖z‖ → |V x z| ≤ ε * ‖z‖ ^ 2) :
    let Displacement := EuclideanSpace ℝ (Fin N)
    let Configuration := Λ → Displacement
    let μ : Measure Configuration := Measure.pi fun _ : Λ =>
      (volume : Measure Displacement)
    let extend := fun (u : Configuration) (x : Fin d → ℤ) =>
      if hx : x ∈ Λ then u ⟨x, hx⟩
      else if hy : x ∈ boundary then η ⟨x, hy⟩ else 0
    let extendFree := fun (u : Configuration) (x : Fin d → ℤ) =>
      if hx : x ∈ Λ then u ⟨x, hx⟩ else 0
    let bondEnergy := fun (v : (Fin d → ℤ) → Displacement) =>
      Sym2.lift ⟨fun x y => ‖v x - v y‖ ^ 2, fun x y => by
        exact congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev (v x) (v y))⟩
    let freeEdges := edges.filter fun e => e.toFinset ⊆ Λ
    let successor := fun (x : Fin d → ℤ) (i : Fin d) =>
      Function.update x i (if x i = b i then a i else x i + 1)
    let pinning := fun u : Configuration => ∑ x : Λ, V x (u x)
    let well := fun (m : ℝ) (w : Displacement) (u : Configuration) =>
      m ^ 2 / 2 * ∑ x : Λ, ‖u x - w‖ ^ 2
    { H : ElasticManifoldData Configuration Displacement //
      (∀ u, H.hamiltonian u =
        κ / 2 * (∑ e ∈ edges, bondEnergy (extend u) e) + pinning u) ∧
      (∀ (m : ℝ), 0 < m → ∀ w u,
        H.confinedDirichlet m w u = H.hamiltonian u + well m w u) ∧
      (∀ (m : ℝ), 0 < m → ∀ w u,
        H.confinedFree m w u =
          κ / 2 * (∑ e ∈ freeEdges, bondEnergy (extendFree u) e) +
            pinning u + well m w u) ∧
      (∀ (m : ℝ), 0 < m → ∀ w u,
        H.confinedPeriodic m w u =
          κ / 2 * (∑ x : Λ, ∑ i : Fin d,
            ‖u x - extendFree u (successor x i)‖ ^ 2) + pinning u + well m w u) ∧
      H.partitionFunction = ∫ u, Real.exp (-β * H.hamiltonian u) ∂μ ∧
      H.freeEnergy = -(1 / β) * Real.log H.partitionFunction ∧
      (∀ u, H.gibbsDensity u = H.partitionFunction⁻¹ *
        Real.exp (-β * H.hamiltonian u)) ∧
      H.gibbsMeasure = μ.withDensity (fun u => ENNReal.ofReal (H.gibbsDensity u)) ∧
      H.zeroTemperatureEquilibria = {u | IsMinOn H.hamiltonian Set.univ u} } :=
  let Displacement := EuclideanSpace ℝ (Fin N)
  let Configuration := Λ → Displacement
  let μ : Measure Configuration := Measure.pi fun _ : Λ =>
    (volume : Measure Displacement)
  let extend := fun (u : Configuration) (x : Fin d → ℤ) =>
    if hx : x ∈ Λ then u ⟨x, hx⟩
    else if hy : x ∈ boundary then η ⟨x, hy⟩ else 0
  let extendFree := fun (u : Configuration) (x : Fin d → ℤ) =>
    if hx : x ∈ Λ then u ⟨x, hx⟩ else 0
  let bondEnergy := fun (v : (Fin d → ℤ) → Displacement) =>
    Sym2.lift ⟨fun x y => ‖v x - v y‖ ^ 2, fun x y => by
      exact congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev (v x) (v y))⟩
  let freeEdges := edges.filter fun e => e.toFinset ⊆ Λ
  let successor := fun (x : Fin d → ℤ) (i : Fin d) =>
    Function.update x i (if x i = b i then a i else x i + 1)
  let pinning := fun u : Configuration => ∑ x : Λ, V x (u x)
  let well := fun (m : ℝ) (w : Displacement) (u : Configuration) =>
    m ^ 2 / 2 * ∑ x : Λ, ‖u x - w‖ ^ 2
  let hamiltonian := fun u : Configuration =>
    κ / 2 * (∑ e ∈ edges, bondEnergy (extend u) e) + pinning u
  let Z := ∫ u, Real.exp (-β * hamiltonian u) ∂μ
  let density := fun u : Configuration => Z⁻¹ * Real.exp (-β * hamiltonian u)
  ⟨{ hamiltonian := hamiltonian
     confinedDirichlet := fun m w u => hamiltonian u + well m w u
     confinedFree := fun m w u =>
       κ / 2 * (∑ e ∈ freeEdges, bondEnergy (extendFree u) e) + pinning u + well m w u
     confinedPeriodic := fun m w u =>
       κ / 2 * (∑ x : Λ, ∑ i : Fin d, ‖u x - extendFree u (successor x i)‖ ^ 2) +
         pinning u + well m w u
     partitionFunction := Z
     freeEnergy := -(1 / β) * Real.log Z
     gibbsDensity := density
     gibbsMeasure := μ.withDensity (fun u => ENNReal.ofReal (density u))
     zeroTemperatureEquilibria := {u | IsMinOn hamiltonian Set.univ u} },
    fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl,
    fun _ => rfl, rfl, rfl⟩

end WantedExt.StatisticalMechanics
