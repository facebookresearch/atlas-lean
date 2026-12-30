/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.UniformOn

/-!
# Local randomizers and the shuffle model

A report can itself encode a nonempty batch of messages. Only the batch length and the
coordinates used by the shuffler need to be measurable functions of the report.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- **Local randomizers and the shuffle model.** For an input type `X`, measurable spaces `Ω`
and `Y` and any probability laws `R x` on `Ω`, the first predicate at `ε₀ : ℝ` means that
`R x E ≤ exp ε₀ * R x' E` for every two inputs and every measurable event `E`.

The local law for `n` users is the product of their report laws, in user order. A report `z`
encodes `extra z + 1` messages in `Y`, given by `message j z` for `0 ≤ j ≤ extra z`, with
`extra` and each coordinate measurable. The trusted shuffler releases just the total length and
the vector of message values in a uniformly random order of all positions, including repeats.
For `n = 0` the vector is empty. The second predicate at `ε : ℝ` and `δ : ℝ≥0∞` means that this
output law is `(ε, δ)`-differentially private for datasets differing in at most one coordinate.
The shuffled privacy predicate does not require the local one as a hypothesis.

Source: introduced here as a measure-valued variant of the models of
[A. Cheu et al., *Distributed Differential Privacy via Shuffling*
(not read; unverified)][cheu2019distributed] and
[U. Erlingsson et al., *Amplification by Shuffling: From Local to Central Differential Privacy
via Anonymity* (not read; unverified)][erlingsson2019amplification]. -/
noncomputable def shufflePrivacy {X Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (R : X → ProbabilityMeasure Ω) (n : ℕ) (extra : Ω → ℕ) (he : Measurable extra)
    (message : ℕ → Ω → Y) (hm : ∀ j, Measurable (message j)) :
    (ℝ → Prop) × (ℝ → ℝ≥0∞ → Prop) :=
  (fun ε₀ ↦ DifferentiallyPrivate (fun _ _ ↦ True) (fun x ↦ (R x : Measure Ω)) ε₀ 0,
   DifferentiallyPrivate hammingAdj (fun x ↦ (shuffledLaw x : Measure (Σ t, Fin t → Y))))
where
  localLaw (x : Fin n → X) : ProbabilityMeasure (Fin n → Ω) :=
    ⟨Measure.pi fun i ↦ (R (x i) : Measure Ω), by infer_instance⟩
  -- Condition on the batch lengths. The output index set depends only on their sum.
  permute (k : Fin n → ℕ) :
      {f : (Fin n → Ω) → Measure (Σ t, Fin t → Y) //
        Measurable f ∧ ∀ z, IsProbabilityMeasure (f z)} := by
    classical
    let I := Σ i, Fin (k i + 1)
    letI : MeasurableSpace (Equiv.Perm I) := ⊤
    let μ := uniformOn (Set.univ : Set (Equiv.Perm I))
    let read : (Fin n → Ω) × Equiv.Perm I → (Σ t, Fin t → Y) := fun p ↦
      ⟨Fintype.card I, fun j ↦
        let a := p.2 ((Fintype.equivFin I).symm j)
        message a.2.val (p.1 a.1)⟩
    have hr : Measurable read := by
      refine measurable_from_prod_countable_left fun σ ↦ ?_
      have hmk : Measurable (Sigma.mk (β := fun t ↦ Fin t → Y) (Fintype.card I)) :=
        .of_le_map (iInf_le _ _)
      refine hmk.comp (Measurable.of_eval fun j ↦ ?_)
      let a := σ ((Fintype.equivFin I).symm j)
      exact (hm a.2.val).comp (measurable_pi_apply (X := fun _ : Fin n ↦ Ω) a.1)
    exact ⟨fun z ↦ (μ.map (Prod.mk z)).map read,
      (Measure.measurable_map read hr).comp Measurable.map_prodMk_left, fun z ↦ by infer_instance⟩
  shuffledLaw (x : Fin n → X) : ProbabilityMeasure (Σ t, Fin t → Y) := by
    let f := fun p : (Fin n → ℕ) × (Fin n → Ω) ↦ (permute p.1).1 p.2
    have hf : Measurable f := measurable_from_prod_countable_right fun k ↦ (permute k).2.1
    have hk : Measurable fun z : Fin n → Ω ↦ fun i ↦ extra (z i) :=
      .of_eval fun i ↦ he.comp (measurable_pi_apply i)
    exact ⟨(localLaw x : Measure (Fin n → Ω)).bind (fun z ↦ f (fun i ↦ extra (z i), z)),
      isProbabilityMeasure_bind (hf.comp (hk.prodMk measurable_id)).aemeasurable
        (Filter.Eventually.of_forall fun z ↦ (permute _).2.2 z)⟩

end Cslib.Crypto.Privacy
