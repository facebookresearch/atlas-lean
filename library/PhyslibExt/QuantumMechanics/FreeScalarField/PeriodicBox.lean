/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Periodic box data for a massive scalar mode

The spatial torus of side `L`, its volume, and the spatial waves, frequencies and
positive-frequency modes of a free massive real scalar field for a finite symmetric set of
retained momenta.

## i. Overview

`WantedExt.Physics.periodicBox_massiveScalarModes` bundles the waves `b`, the frequencies `ω` and
the modes `u` together with their defining properties, as the dependent tuple the planned page
was stated with; it keeps that name so that the page stays linked. The wave of a momentum is
built from the integer triple it comes from, which the momentum determines.

## ii. Key results

- `WantedExt.Physics.periodicBox_massiveScalarModes`: the periodic-box mode data.

## iii. Table of contents

- A. The periodic box and its modes

## iv. References

- David Tong, *Quantum Field Theory*, §2.1, Eqs. (2.79)–(2.82), and §2.3,
  https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html.
- Michael Dine, *Free Scalar Fields*, §1, Eqs. (2)–(4),
  https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf.

## A. The periodic box and its modes
-/

open MeasureTheory Set
open scoped BigOperators

namespace WantedExt.Physics

/-- In units `ℏ = c = 1`, fix `L > 0`, `m > 0` and a nonempty finite set of integer triples
`J` invariant under negation. The spatial torus is the product of three copies of
`AddCircle L = ℝ / (Lℤ)`, with the pushforward of Lebesgue volume on `[0,L)³` and total
mass `V = L³`. Its retained momenta are exactly `K = {2πj/L | j ∈ J}`.

The bundled spatial waves, frequencies and positive-frequency modes satisfy
`bₖ(x) = exp(i k·x) / √V`, `ωₖ = √(m² + ‖k‖²)` and
`uₖ(t,x) = bₖ(x) exp(-i ωₖ t) / √(2ωₖ)`. The spatial exponential is expressed by the
product of the three circle characters, with its formula on every real representative
recorded explicitly. The momentum norm is Euclidean. Periodicity fixes the momentum
spacing; the independently chosen `J` specifies the finite truncation.

Sources: David Tong, *Quantum Field Theory*, §2.1, Eqs. (2.79)–(2.82), and §2.3, periodic
volume before Eq. (2.100),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html;
Michael Dine, *Free Scalar Fields*, §1, Eqs. (2)–(4),
https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf. -/
@[nolint unusedArguments defsWithUnderscore]
public noncomputable def periodicBox_massiveScalarModes (L m : ℝ) (hL : 0 < L) (hm : 0 < m)
    (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty)
    (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J) :
    let T := Fin 3 → AddCircle L
    let q : (Fin 3 → ℝ) → T := fun x i => (x i : AddCircle L)
    let cube : Set (Fin 3 → ℝ) := Set.pi univ (fun _ => Ico 0 L)
    let μ : Measure T := Measure.map q (volume.restrict cube)
    let V : ℝ := L ^ 3
    let momentum : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) :=
      fun j => WithLp.toLp 2 (fun i => 2 * Real.pi * (j i : ℝ) / L)
    let K : Set (EuclideanSpace ℝ (Fin 3)) := momentum '' (J : Set (Fin 3 → ℤ))
    Σ b : K → T → ℂ, Σ ω : K → ℝ,
      {u : K → ℝ → T → ℂ //
        μ univ = ENNReal.ofReal V ∧
        (∀ (j : Fin 3 → ℤ) (hj : j ∈ J) (x : T),
          b ⟨momentum j, mem_image_of_mem momentum hj⟩ x =
            (Real.sqrt V : ℂ)⁻¹ * ∏ i, AddCircle.fourier (j i) (x i)) ∧
        (∀ (j : Fin 3 → ℤ) (hj : j ∈ J) (x : Fin 3 → ℝ),
          b ⟨momentum j, mem_image_of_mem momentum hj⟩ (q x) =
            (Real.sqrt V : ℂ)⁻¹ *
              Complex.exp (Complex.I * (∑ i, momentum j i * x i : ℝ))) ∧
        (∀ k : K, ω k = Real.sqrt (m ^ 2 + ‖k.val‖ ^ 2)) ∧
        (∀ (k : K) (t : ℝ) (x : T),
          u k t x = b k x * Complex.exp (-Complex.I * (ω k : ℂ) * (t : ℂ)) /
            (Real.sqrt (2 * ω k) : ℂ))} := by
  intro T q cube μ V momentum K
  -- The momentum map is injective, since `2π / L ≠ 0`.
  have hinj : Function.Injective momentum := by
    intro j j' h
    funext i
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
    simp only [momentum] at h'
    have : ((j i : ℤ) : ℝ) = (j' i : ℝ) := by
      have := h'
      field_simp at this
      nlinarith [Real.pi_pos]
    exact_mod_cast this
  -- The integer triple of a retained momentum.
  let jOf : K → Fin 3 → ℤ := fun k => Classical.choose k.2
  have hjOf : ∀ k : K, jOf k ∈ J ∧ momentum (jOf k) = k.1 := fun k => Classical.choose_spec k.2
  have hjOf' : ∀ (j : Fin 3 → ℤ) (hj : j ∈ J),
      jOf ⟨momentum j, mem_image_of_mem momentum hj⟩ = j := fun j hj =>
    hinj (hjOf ⟨momentum j, mem_image_of_mem momentum hj⟩).2
  let b : K → T → ℂ := fun k x => (Real.sqrt V : ℂ)⁻¹ * ∏ i, AddCircle.fourier (jOf k i) (x i)
  let ω : K → ℝ := fun k => Real.sqrt (m ^ 2 + ‖k.val‖ ^ 2)
  refine ⟨b, ω, fun k t x => b k x * Complex.exp (-Complex.I * (ω k : ℂ) * (t : ℂ)) /
    (Real.sqrt (2 * ω k) : ℂ), ?_, ?_, ?_, fun _ => rfl, fun _ _ _ => rfl⟩
  · -- The torus has total mass `L ^ 3`, the volume of the cube `[0, L)³`.
    have hq : Measurable q := by fun_prop
    simp only [μ, Measure.map_apply hq MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, cube]
    rw [show (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) L) =
      Set.pi univ fun i : Fin 3 => Ico ((fun _ => (0 : ℝ)) i) ((fun _ => L) i) from rfl,
      Real.volume_pi_Ico]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, V]
    rw [ENNReal.ofReal_pow hL.le]
  · intro j hj x
    simp only [b, hjOf' j hj]
  · -- On a real representative each circle character is a complex exponential.
    intro j hj x
    simp only [b, hjOf' j hj, q]
    congr 1
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [AddCircle.fourier_coe_apply]
    congr 1
    simp only [momentum]
    push_cast
    ring

end WantedExt.Physics
