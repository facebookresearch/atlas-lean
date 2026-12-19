/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ApproximateCoupling
public import MathlibExt.Probability.TotalVariationDistance

/-! # Disagreement bounds for discrete laws -/

public section

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)

namespace MathlibExt.Probability.TotalVariationCoupling

private lemma event_le_of_coupledWithin {α : Type*} {p q : PMF α} {ε : ℝ≥0∞}
    (h : CoupledWithin p q ε) (S : Set α) : p.toOuterMeasure S ≤ q.toOuterMeasure S + ε := by
  obtain ⟨r, rfl, rfl, hr⟩ := coupledWithin_iff.mp h
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  let D := {x : α × α | x.1 ≠ x.2}
  have hsub : Prod.fst ⁻¹' S ⊆ (Prod.snd ⁻¹' S) ∪ D := by
    rintro ⟨a, b⟩ ha
    by_cases hab : a = b
    · exact Or.inl (hab ▸ ha : b ∈ S)
    · exact Or.inr hab
  exact (measure_mono (μ := r.toOuterMeasure) hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hr))

private lemma dist_le_of_coupledWithin {α : Type*} [MeasurableSpace α] {p q : PMF α} {ε : ℝ≥0∞}
    (h : CoupledWithin p q ε) :
    ENNReal.ofReal (totalVariationDist p.toMeasure q.toMeasure) ≤ ε := by
  by_cases hε : ε = ⊤
  · simp [hε]
  apply (ENNReal.ofReal_le_iff_le_toReal hε).mpr
  apply ciSup_le
  intro S
  have hbound {a b : PMF α} (hab : CoupledWithin a b ε) :
      (a.toMeasure S.val).toReal - (b.toMeasure S.val).toReal ≤ ε.toReal := by
    have he := event_le_of_coupledWithin hab S.val
    rw [← a.toMeasure_apply_eq_toOuterMeasure_apply S.property,
      ← b.toMeasure_apply_eq_toOuterMeasure_apply S.property] at he
    have hsum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hε⟩) he
    rw [ENNReal.toReal_add (measure_ne_top _ _) hε] at hsum
    linarith
  exact abs_sub_le_iff.mpr ⟨hbound h, hbound h.symm⟩

/-- **Coupling inequality for functions of one sample.** Let $p$ be a discrete probability law.
For maps $f,g$ to a finite set, the statistical distance of their laws is at most the
probability that $f$ and $g$ disagree on a sample from $p$. More generally, if $p$ and $q$ are
coupled with disagreement probability at most $\varepsilon$, then $p(S)\le q(S)+\varepsilon$
for every event $S$, and their statistical distance is at most $\varepsilon$.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed., [§4.2, proof of Proposition 4.7, equations (4.9)–(4.12), p. 50](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=66).
The event bound is applied here to discrete laws on an arbitrary set. -/
theorem sample_coupling_inequality {Ω : Type*} (p : PMF Ω) :
    (∀ {β : Type*} [Fintype β] (f g : Ω → β),
      MarkovMixing.tvDist (fun b ↦ ((p.map f) b).toReal) (fun b ↦ ((p.map g) b).toReal) ≤
        (p.toOuterMeasure {ω | f ω ≠ g ω}).toReal) ∧
    (letI : MeasurableSpace Ω := ⊤
     ∀ {q : PMF Ω} {ε : ℝ≥0∞}, CoupledWithin p q ε →
       (∀ S, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) ∧
       ENNReal.ofReal (totalVariationDist p.toMeasure q.toMeasure) ≤ ε) := by
  constructor
  · intro β _ f g
    let _ : MeasurableSpace β := ⊤
    let r := p.map (fun ω ↦ (f ω, g ω))
    have hr : IsCoupling (p.map f) (p.map g) r := by
      constructor <;> apply PMF.map_comp
    have hb := tvDist_le_prob_ne hr
    rw [r.toMeasure_apply_eq_toOuterMeasure _, PMF.toOuterMeasure_map_apply] at hb
    exact hb
  · intro q ε h
    let _ : MeasurableSpace Ω := ⊤
    exact ⟨event_le_of_coupledWithin h, dist_le_of_coupledWithin h⟩

end MathlibExt.Probability.TotalVariationCoupling
