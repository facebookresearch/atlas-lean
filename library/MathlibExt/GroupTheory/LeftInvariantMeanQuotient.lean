/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LeftInvariantMean

/-!
# Invariant means on homomorphic images

Precomposition with a surjective group homomorphism transports a left-invariant mean to the
codomain. All bounded functions are taken on the discrete copies of the groups.

## References

* Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
  Proposition 2.1.16(2), p. 74. The source uses right translations; we use left translations
  as in `MetaMathlibExt.LeftInvariantMean`.
-/

@[expose] public section

open BoundedContinuousFunction WithTopology

namespace MetaMathlibExt

variable {G Q : Type*} [Group G] [Group Q]

/-- Push a left-invariant mean `m` through a surjective group homomorphism `φ` by evaluating `m`
on the pullback of each bounded function on the codomain. Surjectivity supplies a lift of every
left translation of the codomain. -/
noncomputable def LeftInvariantMean.mapOfSurjective (m : LeftInvariantMean G) (φ : G →* Q)
    (hφ : Function.Surjective φ) : LeftInvariantMean Q :=
  let φd : C(WithDiscreteTopology G, WithDiscreteTopology Q) :=
    ⟨fun x ↦ toTopology _ (φ (ofTopology x)), continuous_of_discreteTopology⟩
  let pull := compContinuousCLM ℝ ℝ φd
  let positivePull := PositiveLinearMap.mk₀ pull.toLinearMap
    fun f (hf : ∀ x, 0 ≤ f x) x ↦ hf (φd x)
  { toPositiveLinearMap := m.toPositiveLinearMap.comp positivePull
    map_one := by
      change m.toPositiveLinearMap ((1 : WithDiscreteTopology Q →ᵇ ℝ).compContinuous φd) = 1
      rw [one_compContinuous]
      exact m.map_one
    invariant := by
      intro a f
      obtain ⟨g, rfl⟩ := hφ a
      let lg : C(WithDiscreteTopology G, WithDiscreteTopology G) :=
        ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x), continuous_of_discreteTopology⟩
      let lq : C(WithDiscreteTopology Q, WithDiscreteTopology Q) :=
        ⟨fun x ↦ toTopology _ ((φ g)⁻¹ * ofTopology x), continuous_of_discreteTopology⟩
      have hcomp : (f.compContinuous lq).compContinuous φd =
          (f.compContinuous φd).compContinuous lg := by
        ext x
        change f (toTopology _ ((φ g)⁻¹ * φ (ofTopology x))) =
          f (toTopology _ (φ (g⁻¹ * ofTopology x)))
        rw [map_mul, map_inv]
      change m.toPositiveLinearMap ((f.compContinuous lq).compContinuous φd) =
        m.toPositiveLinearMap (f.compContinuous φd)
      rw [hcomp]
      exact m.invariant g (f.compContinuous φd) }

/-- The transported mean evaluates a bounded function by precomposing it with the given
homomorphism and applying the original mean. -/
theorem LeftInvariantMean.mapOfSurjective_apply (m : LeftInvariantMean G) (φ : G →* Q)
    (hφ : Function.Surjective φ) (f : WithDiscreteTopology Q →ᵇ ℝ) :
    (m.mapOfSurjective φ hφ).toPositiveLinearMap f = m.toPositiveLinearMap (f.compContinuous
      ⟨fun x ↦ toTopology _ (φ (ofTopology x)), continuous_of_discreteTopology⟩) :=
  rfl

/-- Every surjective homomorphic image of a group admitting a left-invariant mean admits one.
This is the invariant-mean formulation of Löh, *Group Cohomology*, Proposition 2.1.16(2). -/
theorem nonempty_leftInvariantMean_of_surjective (φ : G →* Q) (hφ : Function.Surjective φ)
    (hm : Nonempty (LeftInvariantMean G)) : Nonempty (LeftInvariantMean Q) := by
  obtain ⟨m⟩ := hm
  exact ⟨m.mapOfSurjective φ hφ⟩

/-- **Invariant means pass to quotients.** For a surjective homomorphism `π : G →* Q` and a
left-invariant mean `m` on `G`, there is a left-invariant mean `M` on `Q` with
`M f = m (f ∘ π)` for every bounded real function `f` on the discrete copy of `Q`.

Source: Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
Proposition 2.1.16(2), p. 74,
https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf.
The source uses right translations; `LeftInvariantMean` uses left translations. -/
theorem exists_leftInvariantMean_of_surjective (m : LeftInvariantMean G) (π : G →* Q)
    (hπ : Function.Surjective π) :
    ∃ M : LeftInvariantMean Q, ∀ f : WithDiscreteTopology Q →ᵇ ℝ,
      M.toPositiveLinearMap f = m.toPositiveLinearMap (f.compContinuous
        ⟨fun x ↦ toTopology _ (π (ofTopology x)), continuous_of_discreteTopology⟩) :=
  ⟨m.mapOfSurjective π hπ, fun f ↦ m.mapOfSurjective_apply π hπ f⟩

end MetaMathlibExt

end
