/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.AverageReplaceOne

/-!
# Expected-gap identity for on-average replace-one stability

The expected generalization gap of a seeded learner — expected true risk minus empirical
risk — equals the expected loss difference between the hypothesis learned from a replaced
sample and the hypothesis learned from the original sample, both evaluated at the replaced
original example (Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory
to Algorithms*, §13.2, Theorem 13.2, Eq. (13.6)). On-average replace-one stability at a rate
(`IsOnAverageReplaceOneStable`, the fixed-size seeded form of Definition 13.3) therefore
bounds the expected gap by that rate.

## Main results

- `map_update_eval_prod_pi`: the joint replace-and-evaluate map preserves the product law.
- `integral_risk_sub_empiricalRisk_eq`: the expected-gap identity.
- `IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le`: stability bounds the gap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Replace-and-evaluate preserves the joint law.** Fix a coordinate `i`. If `S ~ ν^{⊗m}`
and `z' ~ ν` are independent, then the pair `(Function.update S i z', S i)` of the replaced
sample and the original chosen example again has law `ν^{⊗m} ⊗ ν`: the replaced sample keeps
the sample law while the original `S i` is independent of it. This is the exchangeability
ingredient behind the on-average stability identity; it sits next to the first-marginal
statement `map_update_prod_pi`.

Source: the exchange step in the proof of Theorem 13.2 of Shalev-Shwartz and Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*, §13.2. -/
theorem map_update_eval_prod_pi {𝒵 : Type*} [MeasurableSpace 𝒵] {m : ℕ}
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (i : Fin m) :
    ((Measure.pi fun _ : Fin m => ν).prod ν).map
        (fun p => (Function.update p.1 i p.2, p.1 i)) =
      (Measure.pi fun _ : Fin m => ν).prod ν := by
  have hφ : Measurable (fun p : (Fin m → 𝒵) × 𝒵 => (Function.update p.1 i p.2, p.1 i)) :=
    measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst)
  refine (Measure.prod_eq_generateFrom generateFrom_pi MeasurableSpace.generateFrom_measurableSet
    isPiSystem_pi MeasurableSpace.isPiSystem_measurableSet
    (Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn)
    ν.toFiniteSpanningSetsIn ?_).symm
  rintro _ ⟨s, hs, rfl⟩ t (ht : MeasurableSet t)
  have hpre : (fun p : (Fin m → 𝒵) × 𝒵 => (Function.update p.1 i p.2, p.1 i)) ⁻¹'
      (Set.univ.pi s ×ˢ t) = Set.univ.pi (Function.update s i t) ×ˢ s i := by
    ext ⟨S, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Function.update_apply]
    grind
  rw [Measure.map_apply hφ ((MeasurableSet.univ_pi fun j => hs j trivial).prod ht), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ν (s j)) (Finset.mem_univ i), Function.update_self,
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- For probability laws `ν` and `ρ`, the product law with a uniform coordinate in `Fin m` is
`m⁻¹` times the sum over `j` of the laws with that coordinate fixed to `j` (both are zero when
`m = 0`). -/
private lemma prod_uniformOn_eq_sum (𝒵 R : Type*) [MeasurableSpace 𝒵] [MeasurableSpace R]
    (m : ℕ) (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ρ : Measure R) [IsProbabilityMeasure ρ] :
    (Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)) =
      (m : ENNReal)⁻¹ • ∑ j : Fin m, ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)).map
        (Prod.map id (Prod.map id (Prod.mk j))) := by
  have hU : uniformOn (Set.univ : Set (Fin m)) =
      (m : ENNReal)⁻¹ • Measure.sum fun j => Measure.dirac j := by
    ext s
    rw [uniformOn_univ, ← Measure.count, Fintype.card_fin, smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
  simp_rw [hU, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_sum_left,
    Measure.prod_sum_right, Measure.sum_fintype, Measure.dirac_prod,
    ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap measurable_prodMk_left),
    ← Measure.map_prod_map _ _ measurable_id measurable_prodMk_left, Measure.map_id]

/-- For `m ≥ 1` and probability laws `ν` and `ρ`, a real-valued function that is integrable for the
product law with a uniform coordinate in `Fin m` is integrable with that coordinate fixed to any
`j`, and its integral is the average over `j` of the integrals with the coordinate fixed. -/
private lemma integrable_slice {𝒵 R : Type*} [MeasurableSpace 𝒵] [MeasurableSpace R]
    {m : ℕ} [NeZero m] {F : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ}
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ρ : Measure R) [IsProbabilityMeasure ρ]
    (hF : Integrable F ((Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)))) :
    (∀ j, Integrable (fun y : (Fin m → 𝒵) × 𝒵 × R => F (y.1, y.2.1, j, y.2.2))
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))) ∧
    ∫ x, F x ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      (m⁻¹ : ℝ) * ∑ j, ∫ y : (Fin m → 𝒵) × 𝒵 × R, F (y.1, y.2.1, j, y.2.2)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) := by
  have he (j : Fin m) : MeasurableEmbedding
      (Prod.map id (Prod.map id (Prod.mk j)) : (Fin m → 𝒵) × 𝒵 × R → _) :=
    .prodMap .id (.prodMap .id (.prodMk_left j .id))
  rw [prod_uniformOn_eq_sum] at hF ⊢
  rw [integrable_smul_measure (by simp) (by simp [NeZero.ne m]), integrable_finsetSum_measure] at hF
  refine ⟨fun j => (he j).integrable_map_iff.1 (hF j (Finset.mem_univ j)), ?_⟩
  rw [integral_smul_measure, integral_finsetSum_measure hF]
  simp [(he _).integral_map, Prod.map]

/-- **Expected generalization gap as a replace-one difference.** Let `ν` be a probability law
on examples, `S ~ ν^{⊗m}` an i.i.d. sample of positive size `m`, `z' ~ ν` a fresh example, `i`
a uniform coordinate and `r ~ ρ` a seed, all independent. Then the expected gap between the
true risk `risk` and the empirical risk `empiricalRisk` of the learned hypothesis `A S r`
equals the expected replaced-minus-original loss difference of `IsOnAverageReplaceOneStable`:
`L (A (Function.update S i z') r) (S i) - L (A S r) (S i)`. Both runs use the same seed and
both losses are evaluated at the original `S i`, not at the fresh example.

The two integrability hypotheses are exactly those of `IsOnAverageReplaceOneStable`: they give
finite expectations for almost every sample-and-seed fibre, so the Bochner integral in `risk`
is not being used at a nonintegrable junk value in this equality; a null set of fibres may
still take the Bochner zero value without affecting the outer integral. No joint measurability
or bounded-loss hypothesis is needed. The size `m` is positive (`NeZero m`), and `ν` and `ρ`
are probability laws; the source rate across all sizes and its monotonicity are outside this
fixed-size form.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, §13.2, Theorem 13.2, Eq. (13.6) (the proof exchanges the fresh example with the
chosen coordinate and writes the empirical risk as the uniform average over sample points). -/
theorem integral_risk_sub_empiricalRisk_eq {𝒵 H R : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace R] {m : ℕ} [NeZero m] (L : H → 𝒵 → ℝ) (A : (Fin m → 𝒵) → R → H)
    (ρ : Measure R) [IsProbabilityMeasure ρ] (ν : Measure 𝒵) [IsProbabilityMeasure ν] :
    let μ := (Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))
    let replaced : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, z', i, r) =>
      L (A (Function.update S i z') r) (S i)
    let original : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, _, i, r) =>
      L (A S r) (S i)
    Integrable replaced μ → Integrable original μ →
      (∫ x, (risk L ν (A x.1 x.2) - empiricalRisk L x.1 (A x.1 x.2))
        ∂((Measure.pi fun _ : Fin m => ν).prod ρ)) =
        ∫ x, (replaced x - original x) ∂μ := by
  dsimp only
  intro hreplaced horiginal
  have hreassoc : MeasurePreserving (Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc)
      (((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν)
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
    ((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc _ ρ ν)
  have hreassoc' : MeasurableEmbedding
      (Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc : ((Fin m → 𝒵) × R) × 𝒵 → _) :=
    (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).measurableEmbedding
  have hφ (j : Fin m) : MeasurePreserving
      (fun p : (Fin m → 𝒵) × 𝒵 × R => (Function.update p.1 j p.2.1, p.1 j, p.2.2))
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
    (measurePreserving_prodAssoc _ ν ρ).comp (((⟨measurable_update'.prodMk
      ((measurable_pi_apply j).comp measurable_fst), map_update_eval_prod_pi ν j⟩ :
        MeasurePreserving _ _ _).prod (MeasurePreserving.id ρ)).comp
      (measurePreserving_prodAssoc _ ν ρ).symm)
  have hφ' (j : Fin m) : MeasurableEmbedding
      (fun p : (Fin m → 𝒵) × 𝒵 × R => (Function.update p.1 j p.2.1, p.1 j, p.2.2)) :=
    (MeasurableEquiv.ofInvolutive _ (fun p => by simp) (hφ j).measurable).measurableEmbedding
  obtain ⟨hRint, hR⟩ := integrable_slice ν ρ hreplaced
  obtain ⟨hOint, hO⟩ := integrable_slice ν ρ horiginal
  have hK : Integrable (fun w : ((Fin m → 𝒵) × R) × 𝒵 => L (A w.1.1 w.1.2) w.2)
      (((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν) :=
    (hreassoc.integrable_comp_emb hreassoc').2 (((hφ 0).integrable_comp_emb (hφ' 0)).1 (hRint 0) :
      Integrable (fun y : (Fin m → 𝒵) × 𝒵 × R => L (A y.1 y.2.2) y.2.1) _)
  have hRj (j : Fin m) : ∫ y : (Fin m → 𝒵) × 𝒵 × R,
      L (A (Function.update y.1 j y.2.1) y.2.2) (y.1 j)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫ x : (Fin m → 𝒵) × R, risk L ν (A x.1 x.2) ∂((Measure.pi fun _ : Fin m => ν).prod ρ) :=
    ((hφ j).integral_comp (hφ' j) fun y => L (A y.1 y.2.2) y.2.1).trans
      ((hreassoc.integral_comp hreassoc' _).symm.trans (integral_prod _ hK))
  have hjoint (j : Fin m) : Integrable (fun x : (Fin m → 𝒵) × R => L (A x.1 x.2) (x.1 j))
      ((Measure.pi fun _ : Fin m => ν).prod ρ) :=
    (Integrable.comp_fst_iff (IsProbabilityMeasure.ne_zero ν)).1
      ((hreassoc.integrable_comp_emb hreassoc').2 (hOint j))
  have hOj (j : Fin m) : ∫ y : (Fin m → 𝒵) × 𝒵 × R, L (A y.1 y.2.2) (y.1 j)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫ x : (Fin m → 𝒵) × R, L (A x.1 x.2) (x.1 j) ∂((Measure.pi fun _ : Fin m => ν).prod ρ) :=
    (hreassoc.integral_comp hreassoc' _).symm.trans
      ((integral_fun_fst fun x : (Fin m → 𝒵) × R => L (A x.1 x.2) (x.1 j)).trans (by simp))
  refine (integral_sub hK.integral_prod_left
    ((integrable_finsetSum _ fun j _ => hjoint j).const_mul _)).trans ?_
  rw [integral_sub hreplaced horiginal, hR, hO]
  simp [hRj, hOj, risk, integral_const_mul, integral_finsetSum _ fun j _ => hjoint j, NeZero.ne m]

/-- **On-average replace-one stability bounds the expected gap.** Under the same two
integrability hypotheses as `integral_risk_sub_empiricalRisk_eq`, if the seeded learner is
`IsOnAverageReplaceOneStable` at rate `ε`, then the expected true-risk-minus-empirical-risk
gap is at most `ε`. Deterministic learners are the one-point seed case.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, §13.2, Definition 13.3 applied to Theorem 13.2, Eq. (13.6). -/
theorem IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le {𝒵 H R : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace R] {m : ℕ} [NeZero m] {L : H → 𝒵 → ℝ}
    {A : (Fin m → 𝒵) → R → H} {ρ : Measure R} [IsProbabilityMeasure ρ] {ε : ℝ}
    (hstab : IsOnAverageReplaceOneStable L A ρ ε) (ν : Measure 𝒵) [IsProbabilityMeasure ν] :
    let μ := (Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))
    let replaced : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, z', i, r) =>
      L (A (Function.update S i z') r) (S i)
    let original : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, _, i, r) =>
      L (A S r) (S i)
    Integrable replaced μ → Integrable original μ →
      (∫ x, (risk L ν (A x.1 x.2) - empiricalRisk L x.1 (A x.1 x.2))
        ∂((Measure.pi fun _ : Fin m => ν).prod ρ)) ≤ ε := by
  dsimp only
  intro hreplaced horiginal
  rw [integral_risk_sub_empiricalRisk_eq L A ρ ν hreplaced horiginal]
  exact hstab ν hreplaced horiginal

end CSLibExt.MachineLearning.GeneralizationBounds
