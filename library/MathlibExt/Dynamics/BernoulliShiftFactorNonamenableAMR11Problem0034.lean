/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BernoulliFactor.Streams
import MathlibExt.MeasureTheory.Measure.StandardIsomorphism

/-!
# Bernoulli shifts over non-amenable groups

UnsolvedMath record UM-01200034 (`AMR-011-0034`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

We use a sparse set of marked sites with protected binary labels. At these sites a family of
random walks supplies possible edges, tested in pairs by the labels. The spectral bound makes
cycles rare enough to leave more than two bridges per mark on average. Equivariant matching and
repeated parity readings give independent binary streams. A measurable sampler on each stream
then gives the uniform three-shift.
-/

namespace MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted

open MeasureTheory ProbabilityTheory BernoulliFactor
open scoped ENNReal

/-- The uniform Bernoulli measure on `{0, 1, 2}^Γ`. -/
@[expose] public noncomputable def threeShiftMeasure (Γ : Type*) :
    MeasureTheory.Measure (Γ → Fin 3) :=
  MeasureTheory.Measure.infinitePi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))

/-- Abért's Question 34, answered: for every countable non-amenable group `Γ` the Bernoulli shift
`{0, 1}^Γ` factors onto `{0, 1, 2}^Γ` (uniform base measures): some measurable `Γ`-equivariant map
pushes the first measure to the second. -/
@[expose] public def nonamenableTwoShiftFactorsOntoThreeShift : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ], ¬ IsAmenable Γ →
    ∃ Φ : (Γ → Fin 2) → (Γ → Fin 3), Measurable Φ ∧
      (∀ (γ : Γ) (x : Γ → Fin 2), Φ (shift γ x) = shift γ (Φ x)) ∧
      (twoShiftMeasure Γ).map Φ = threeShiftMeasure Γ

private lemma sampler : ∃ f : (ℕ → Fin 2) → Fin 3,
    MeasurePreserving f (twoShiftMeasure ℕ) (uniformOn Set.univ) := by
  have : NullSingletonClass (twoShiftMeasure ℕ) := by
    constructor
    intro x
    refine le_bot_iff.mp (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (1 / 2 : ℝ≥0∞) < 1 by norm_num)) (Filter.Eventually.of_forall fun n => ?_))
    let S := (↑(Finset.range n) : Set ℕ).pi (fun i => {x i})
    have hs : {x} ⊆ S := Set.singleton_subset_iff.mpr (fun _ _ => rfl)
    refine (measure_mono hs).trans_eq ?_
    unfold S twoShiftMeasure
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    simp [uniformOn_univ]
  obtain ⟨e, he⟩ := MathlibExt.StandardProbabilitySpace.exists_measurableEquiv
    (twoShiftMeasure ℕ) ((uniformOn (Set.univ : Set (Fin 3))).prod (twoShiftMeasure ℕ))
  exact ⟨_, measurePreserving_fst.comp he⟩

/--
Resolved true: Bowen proved that for every countable non-amenable group all Bernoulli shifts are
weakly isomorphic (each factors onto the other); in particular the uniform 2-shift factors onto the
uniform 3-shift. Source: M. Abért, Some questions (2010), Question 34,
https://www.renyi.hu/~abert/questions.pdf; resolution: L. Bowen, Finitary random interlacements and
the Gaboriau-Lyons problem, Geom. Funct. Anal. 29 (2019), 659-689, arXiv:1707.09573, Corollary 1.3,
i.e. factor onto each other (Ornstein–Weiss had the 2-shift onto the 4-shift for the free group of
rank 2), https://arxiv.org/abs/1707.09573.
-/
public theorem nonamenableTwoShiftFactorsOntoThreeShift_holds :
    nonamenableTwoShiftFactorsOntoThreeShift := by
  intro Γ _ _ hna
  obtain ⟨Y, hY, hy, hmap⟩ := exists_streams hna
  obtain ⟨f, hf⟩ := sampler
  let Z := MeasurableEquiv.curry Γ ℕ (Fin 2)
  let F := fun (x : Γ → ℕ → Fin 2) (g : Γ) => f (x g)
  have hF : Measurable F := Measurable.of_eval fun g => hf.measurable.comp (measurable_pi_apply g)
  refine ⟨F ∘ Z ∘ Y, hF.comp (Z.measurable.comp hY), ?_, ?_⟩
  · intro γ x
    funext g
    exact congrArg f (funext fun n => hy x γ⁻¹ g n)
  · have hZ : (twoShiftMeasure (Γ × ℕ)).map Z =
        Measure.infinitePi (fun _ : Γ => twoShiftMeasure ℕ) :=
      Measure.infinitePi_map_curry (fun (_ : Γ) (_ : ℕ) => uniformOn (Set.univ : Set (Fin 2)))
    rw [← Measure.map_map hF (Z.measurable.comp hY), ← Measure.map_map Z.measurable hY, hmap, hZ]
    unfold F threeShiftMeasure
    rw [Measure.infinitePi_map_pi _ (f := fun _ => f) (fun _ => hf.measurable)]
    simp_rw [hf.map_eq]

end MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted
