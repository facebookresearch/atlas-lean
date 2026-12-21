/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.OccupationKets
public import PhyslibExt.QuantumMechanics.FreeScalarField.PeriodicBox
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A free real scalar field with a finite mode cutoff

The periodic box selects the allowed momenta and a finite symmetric set `K` of them is retained.
Each retained momentum labels both a spatial wave and a bosonic oscillator of the occupation
domain, so the regulated field and its conjugate momentum are finite sums of creation and
annihilation maps on the finite-particle domain, weighted by the positive-frequency modes.

## Main definitions

* `PhyslibExt.QuantumMechanics.FreeScalarField.finiteModeScalarField`: the regulated field
  `φ_K(t,x)` and its conjugate momentum `π_K(t,x)`, as operators on the finite span.

The undocumented theorem `hasDerivAt_finiteModeScalarField` checks that the momentum is the time
derivative of the field, taken on each input ket.
-/

@[expose] public section

open scoped ComplexConjugate

namespace PhyslibExt.QuantumMechanics.FreeScalarField

open WantedExt.Physics MathlibExt.Physics

-- The momentum `2πj/L` of an integer triple `j`, as in `periodicBox_massiveScalarModes`.
@[nolint docBlame]
noncomputable abbrev boxMomentum (L : ℝ) (j : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => 2 * Real.pi * (j i : ℝ) / L)

-- The retained momenta `K = {2πj/L | j ∈ J}`.
@[nolint docBlame]
noncomputable abbrev retainedMomenta (L : ℝ) (J : Finset (Fin 3 → ℤ)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  boxMomentum L '' (J : Set (Fin 3 → ℤ))

-- The creation and the annihilation maps on the finite-particle domain over a label type `ι`
-- that a proof `h` of the statement of `MathlibExt.Physics.occupationKets_ladderMaps` provides.
-- The `Nonempty` instance only serves to state `h`.
@[nolint docBlame unusedArguments]
noncomputable def ladderMapsOf (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (h : type_of% (occupationKets_ladderMaps ι)) :
    (ι → Module.End ℂ ((ι → ℕ) →₀ ℂ)) × (ι → Module.End ℂ ((ι → ℕ) →₀ ℂ)) :=
  let operators := Classical.choose (Classical.choose_spec (Classical.choose_spec h).2).2.2.2.2
  (operators.1, operators.2.1)

-- The creation and the annihilation maps on the finite-particle domain over a label type `ι`:
-- the unique maps that `MathlibExt.Physics.occupationKets_ladderMaps` provides.
@[nolint docBlame]
noncomputable def ladderMaps (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    (ι → Module.End ℂ ((ι → ℕ) →₀ ℂ)) × (ι → Module.End ℂ ((ι → ℕ) →₀ ℂ)) :=
  ladderMapsOf ι (occupationKets_ladderMaps ι)

/-- **A free real scalar field with a finite mode cutoff.** In units `ℏ = c = 1`, fix `L > 0`,
`m > 0` and a nonempty finite set `J` of integer triples with `J = -J`, and take the periodic box
data of `WantedExt.Physics.periodicBox_massiveScalarModes`: the retained momenta
`K = {2πj/L | j ∈ J}`, the frequencies `ω_k` and the positive-frequency modes `u_k(t,x)` on the
torus `T = (ℝ/Lℤ)³`. The same `k ∈ K` labels an oscillator of the occupation domain
`D = (K → ℕ) →₀ ℂ` of `MathlibExt.Physics.occupationKets_ladderMaps`, whose creation and
annihilation maps are `a_k†` and `a_k`; no mode has an occupation ceiling.

For real time `t` and position `x ∈ T`, the regulated field and its conjugate momentum are the
operators on `D`
`φ_K(t,x) = ∑_{k ∈ K} (u_k(t,x) a_k + conj(u_k(t,x)) a_k†)` and
`π_K(t,x) = ∂_t φ_K(t,x) = -i ∑_{k ∈ K} ω_k (u_k(t,x) a_k - conj(u_k(t,x)) a_k†)`,
returned in this order. The derivative is taken on each input ket
(`hasDerivAt_finiteModeScalarField`). Both act on the finite span `D`, not on its Hilbert
completion.

The Fourier sum is restricted to `K`.

Source: [D. Tong, *Quantum Field Theory* (§2.2, Eqs. (2.93)–(2.95), the field and its momentum)
(not read; unverified)][tongQFTFreeFields]; [M. Dine, *Free Scalar Fields* (§1,
Eqs. (2)–(7), the box normalization)
(not read; unverified)][dineFreeScalar]. -/
noncomputable def finiteModeScalarField (L m : ℝ) (hL : 0 < L) (hm : 0 < m)
    (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty) (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J) :
    (ℝ → (Fin 3 → AddCircle L) → Module.End ℂ ((retainedMomenta L J → ℕ) →₀ ℂ)) ×
      (ℝ → (Fin 3 → AddCircle L) → Module.End ℂ ((retainedMomenta L J → ℕ) →₀ ℂ)) :=
  let data := periodicBox_massiveScalarModes L m hL hm J hJ hneg
  let ω : retainedMomenta L J → ℝ := data.2.1
  let u : retainedMomenta L J → ℝ → (Fin 3 → AddCircle L) → ℂ := data.2.2.1
  letI : Fintype (retainedMomenta L J) := (J.finite_toSet.image (boxMomentum L)).fintype
  letI : DecidableEq (retainedMomenta L J) := Classical.decEq _
  haveI : Nonempty (retainedMomenta L J) :=
    ⟨⟨boxMomentum L hJ.choose, Set.mem_image_of_mem _ hJ.choose_spec⟩⟩
  let creation := (ladderMaps (retainedMomenta L J)).1
  let annihilation := (ladderMaps (retainedMomenta L J)).2
  (fun t x => ∑ k, (u k t x • annihilation k + conj (u k t x) • creation k),
    fun t x => -Complex.I • ∑ k,
      (ω k : ℂ) • (u k t x • annihilation k - conj (u k t x) • creation k))

-- The maps of `ladderMaps` satisfy the defining relations of
-- `MathlibExt.Physics.occupationKets_ladderMaps` on occupation kets.
theorem ladderMaps_spec (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    (∀ (k : ι) (n : ι → ℕ), (ladderMaps ι).1 k (Finsupp.single n 1) =
      (Real.sqrt ((n k : ℝ) + 1) : ℂ) • Finsupp.single (n + Pi.single k 1) 1) ∧
    (∀ (k : ι) (n : ι → ℕ), 0 < n k → (ladderMaps ι).2 k (Finsupp.single n 1) =
      (Real.sqrt (n k : ℝ) : ℂ) • Finsupp.single (n - Pi.single k 1) 1) ∧
    (∀ (k : ι) (n : ι → ℕ), n k = 0 → (ladderMaps ι).2 k (Finsupp.single n 1) = 0) := by
  have hs := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (occupationKets_ladderMaps ι)).2).2.2.2.2
  exact ⟨hs.1.1, hs.1.2.1, hs.1.2.2.1⟩

-- The momentum is the time derivative of the field, taken on each input ket: for every ket `v`
-- and every occupation `n`, the `n`-th coefficient of `π_K(t,x) v` is the derivative at `t` of
-- the `n`-th coefficient of `φ_K(s,x) v`.
theorem hasDerivAt_finiteModeScalarField (L m : ℝ) (hL : 0 < L) (hm : 0 < m)
    (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty) (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J)
    (x : Fin 3 → AddCircle L) (v : (retainedMomenta L J → ℕ) →₀ ℂ)
    (n : retainedMomenta L J → ℕ) (t : ℝ) :
    HasDerivAt (fun s => (finiteModeScalarField L m hL hm J hJ hneg).1 s x v n)
      ((finiteModeScalarField L m hL hm J hJ hneg).2 t x v n) t := by
  simp only [finiteModeScalarField, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  set data := periodicBox_massiveScalarModes L m hL hm J hJ hneg
  have hu := data.2.2.2.2.2.2.2
  refine HasDerivAt.fun_sum fun k _ => ?_
  -- Each mode is `b_k(x) e^{-iω_k s} / √(2ω_k)`, so its time derivative is `-iω_k` times itself.
  have hU : HasDerivAt (fun s : ℝ => data.2.2.1 k s x)
      (-Complex.I * (data.2.1 k : ℂ) * data.2.2.1 k t x) t := by
    have e : (fun s : ℝ => data.2.2.1 k s x) = fun s : ℝ =>
        data.1 k x * Complex.exp (-Complex.I * (data.2.1 k : ℂ) * (s : ℂ)) /
          (Real.sqrt (2 * data.2.1 k) : ℂ) := funext fun s => hu k s x
    rw [e, hu k t x]
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-Complex.I * (data.2.1 k : ℂ) * z))
        (Complex.exp (-Complex.I * (data.2.1 k : ℂ) * (t : ℂ)) * (-Complex.I * (data.2.1 k : ℂ)))
        (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (-Complex.I * (data.2.1 k : ℂ))).cexp
    have h2 := (h1.comp_ofReal.const_mul (data.1 k x)).div_const (Real.sqrt (2 * data.2.1 k) : ℂ)
    convert h2 using 1
    ring
  have hUc : HasDerivAt (fun s : ℝ => conj (data.2.2.1 k s x))
      (conj (-Complex.I * (data.2.1 k : ℂ) * data.2.2.1 k t x)) t := hU.star
  convert (hU.mul_const _).add (hUc.mul_const _) using 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

end PhyslibExt.QuantumMechanics.FreeScalarField

end
