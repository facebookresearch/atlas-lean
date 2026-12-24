/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.QuotientCombiner
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Benjamini–Hochberg with e-value weights

`epBHRejections` uses unnormalised weights. `integral_fdp_epBH_le_of_fixed_weights` bounds
its false discovery rate for fixed weights under threshold PRDS. `integral_fdp_epBH_eq_average`
expresses the rate for independent input vectors as an average over fixed weights.
-/

public section

namespace Domains.Biology.StatisticalGenetics

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open WantedExt.Biology.QuotientCombinerWanted
open scoped ENNReal

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **Benjamini–Hochberg rejections with e-value weights.** For $m$ p-values in $[0,1]$,
weights in $[0,\infty]$ and a real level $q$, apply Benjamini–Hochberg at level $q$ to
$\min(p_i/w_i,1)$ without normalising the weights. Here $0/0=0$, $p/0=\infty$ for $p>0$
and $p/\infty=0$. An empty family gives no rejections.

Source: [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple
testing* (Definition 4.2) (not read; unverified)][ignatiadis2023eweights]. -/
noncomputable def epBHRejections (q : ℝ) (p : Fin m → unitInterval) (w : Fin m → ℝ≥0∞) :
    Finset (Fin m) :=
  bhRejections q fun i => (quotientCombiner (p i) (w i) : ℝ)

/-- **Positive regression dependence given p-value thresholds.** Given a measure $\mu$,
a vector $P$ taking values in $[0,1]^m$ and a set $H_0$ of null indices, require for each
$i\in H_0$ and measurable increasing subset $D$ of the cube that the ratio
$\mu(P\in D,P_i\le t)/\mu(P_i\le t)$ be nondecreasing in the real threshold $t$.
Use real masses (infinite mass converts to zero) and zero for a zero denominator.
For measurable $P$ on a probability space this is monotonicity of the conditional
probability given $P_i\le t$ wherever defined. The condition is vacuous for empty $H_0$.

Source: [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple
testing* (Definitions 2.2, 2.4 and 2.9; Assumption 4.6)
(not read; unverified)][ignatiadis2023eweights]. -/
def IsThresholdPRDSOn (μ : Measure Ω) (P : Ω → Fin m → unitInterval) (H0 : Finset (Fin m)) :
    Prop :=
  ∀ i ∈ H0, ∀ D : Set (Fin m → unitInterval), MeasurableSet D → IsUpperSet D →
    Monotone fun t : ℝ => μ.real (P ⁻¹' D ∩ {ω | (P ω i : ℝ) ≤ t}) /
      μ.real {ω | (P ω i : ℝ) ≤ t}

private theorem measurable_score {X : Ω → unitInterval} {Y : Ω → ℝ≥0∞}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => (quotientCombiner (X ω) (Y ω) : ℝ) :=
  (((measurable_subtype_coe.comp hX).ennreal_ofReal.div hY).min
    measurable_const).ennreal_toReal

/-- **Averaging the false discovery rate over independent weights.** For measurable,
independent vectors $P\in[0,1]^m$ and $E\in[0,\infty]^m$ on a probability space, the
expected false discovery proportion of e-weighted Benjamini–Hochberg at any real level $q$
with null set $H_0$ equals the average over the law of $E$ of the fixed-weight rate for $P$.
The procedure applies Benjamini–Hochberg to $\min(P_i/E_i,1)$, with $0/0=0$, positive
values divided by zero clipped to one and division by infinity giving zero. The proportion
is the fraction of rejections that are null, or zero for no rejections. No independence
within either vector is required.

Source: [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple
testing* (Assumption 4.6 and Theorem 4.7) (not read; unverified)][ignatiadis2023eweights]. -/
theorem integral_fdp_epBH_eq_average (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Fin m → unitInterval) (E : Ω → Fin m → ℝ≥0∞) (hP : Measurable P)
    (hE : Measurable E) (hind : IndepFun P E μ) (H0 : Finset (Fin m)) (q : ℝ) :
    ∫ ω, falseDiscoveryProportion H0 (epBHRejections q (P ω) (E ω)) ∂μ =
      ∫ w, (∫ ω, falseDiscoveryProportion H0 (epBHRejections q (P ω) w) ∂μ) ∂(μ.map E) := by
  let f := fun x : (Fin m → ℝ≥0∞) × (Fin m → unitInterval) =>
    falseDiscoveryProportion H0 (epBHRejections q x.2 x.1)
  have hf : Measurable f := measurable_falseDiscoveryProportion_bhRejections
    (Ω := (Fin m → ℝ≥0∞) × (Fin m → unitInterval))
    (fun i x => (quotientCombiner (x.2 i) (x.1 i) : ℝ))
    (fun i => measurable_score ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)) H0 q
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable
    hP.aemeasurable).mp hind.symm
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hE.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hP.aemeasurable).2 inferInstance
  have hfi : Integrable f ((μ.map E).prod (μ.map P)) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f x from falseDiscoveryProportion_nonneg _ _)]
    exact falseDiscoveryProportion_le_one _ _
  calc
    _ = ∫ x, f x ∂(μ.map (fun ω => (E ω, P ω))) :=
      (integral_map (hE.prodMk hP).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ w, (∫ p, f (w, p) ∂(μ.map P)) ∂(μ.map E) := by
      rw [hprod, integral_prod f hfi]
    _ = _ := integral_congr_ae (.of_forall fun w =>
      integral_map hP.aemeasurable (hf.comp measurable_prodMk_left).aestronglyMeasurable)

-- A slice with r = k + 1 contributes at most c times the increment of the conditional CDF.
private theorem slice_bound {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {k : ℕ}
    (hb : b ≤ c * (k + 1 : ℕ)) : a * (1 / (k + 1 : ℕ)) ≤ c * (a / b) := by
  rcases (ha.trans hab).eq_or_lt with h | h
  · simp [show a = 0 from le_antisymm (hab.trans h.ge) ha]
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hk]
  calc
    a = a / b * b := (div_mul_cancel₀ a h.ne').symm
    _ ≤ a / b * (c * (k + 1 : ℕ)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

private theorem contribution_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : Ω → Fin m → unitInterval} (hP : Measurable P) {H0 : Finset (Fin m)}
    (hdep : IsThresholdPRDSOn μ P H0) {i : Fin m} (hi : i ∈ H0)
    (hvalid : IsValidPValue μ (fun ω => (P ω i : ℝ)))
    {r : (Fin m → unitInterval) → ℕ} (hr : Measurable r) (ha : Antitone r)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, (∑ k ∈ Finset.range m,
      {ω | r (P ω) = k + 1 ∧ (P ω i : ℝ) ≤ c * (k + 1 : ℕ)}.indicator
        (fun _ => 1 / ((k + 1 : ℕ) : ℝ)) ω) ∂μ ≤ c := by
  let D (k : ℕ) := {p | r p ≤ k}
  let B (k : ℕ) := {ω | (P ω i : ℝ) ≤ c * k}
  let A (j k : ℕ) := P ⁻¹' D j ∩ B k
  let F (j k : ℕ) := μ.real (A j k) / μ.real (B k)
  have hd (k) : MeasurableSet (D k) := measurableSet_le hr measurable_const
  have hb (k) : MeasurableSet (B k) :=
    measurableSet_le (measurable_subtype_coe.comp hP.eval) measurable_const
  have hA (j k) : MeasurableSet (A j k) := (hP (hd j)).inter (hb k)
  have hmono (k : ℕ) : F k k ≤ F k (k + 1) := by
    apply hdep i hi (D k) (hd k) (fun _ _ hxy hx => (ha hxy).trans hx)
    gcongr
    exact Nat.le_succ k
  have hmass (k : ℕ) : μ.real (B k) ≤ c * k := by
    rcases le_total (c * k) 1 with h | h
    · exact valid_measureReal_le hvalid (by positivity) h
    · exact measureReal_le_one.trans h
  let S (k : ℕ) := A (k + 1) (k + 1) \ A k (k + 1)
  have hs (k) : MeasurableSet (S k) := (hA _ _).diff (hA _ _)
  have heq (k : ℕ) : {ω | r (P ω) = k + 1 ∧ (P ω i : ℝ) ≤ c * (k + 1 : ℕ)} = S k := by
    ext ω
    simp only [S, A, D, B, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨⟨h.le, ht⟩, fun h' => (Nat.not_succ_le_self k) (h.ge.trans h'.1)⟩
    · rintro ⟨⟨hle, ht⟩, hn⟩
      have hgt : ¬ r (P ω) ≤ k := fun h => hn ⟨h, ht⟩
      exact ⟨by omega, ht⟩
  simp_rw [heq]
  rw [integral_finsetSum _ (fun k _ => (integrable_const _).indicator (hs k))]
  calc
    _ ≤ ∑ k ∈ Finset.range m, c * (F (k + 1) (k + 1) - F k k) := by
      apply Finset.sum_le_sum
      intro k _
      rw [integral_indicator_const _ (hs k), smul_eq_mul]
      have hsub : A k (k + 1) ⊆ A (k + 1) (k + 1) := fun ω h =>
        ⟨Nat.le_succ_of_le h.1, h.2⟩
      have hle : μ.real (S k) ≤ μ.real (B (k + 1)) := measureReal_mono fun ω h => h.1.2
      refine (slice_bound measureReal_nonneg hle (hmass (k + 1))).trans ?_
      apply mul_le_mul_of_nonneg_left _ hc
      rw [show μ.real (S k) = _ from measureReal_sdiff hsub (hA _ _), sub_div]
      exact sub_le_sub_left (hmono k) _
    _ = c * (F m m - F 0 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => F k k)]
    _ ≤ c := by
      have h1 : F m m ≤ 1 := div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right)
        measureReal_nonneg
      have h0 : 0 ≤ F 0 0 := div_nonneg measureReal_nonneg measureReal_nonneg
      exact mul_le_of_le_one_right hc ((sub_le_self _ h0).trans h1)

private theorem rejection_threshold {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (p : Fin m → unitInterval) (w : Fin m → ℝ≥0∞) {i : Fin m} (hw : w i ≠ ∞)
    (hi : i ∈ epBHRejections q p w) :
    (p i : ℝ) ≤ q * (w i).toReal / m * (epBHRejections q p w).card := by
  let x := fun j => (quotientCombiner (p j) (w j) : ℝ)
  let t := q * bhIndex q x / m
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t < 1 := by
    apply lt_of_le_of_lt _ hq'
    have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
    exact (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast bhIndex_le q x) hq)
  have hle : x i ≤ t := (Finset.mem_filter.mp hi).2
  have hmin : min (ENNReal.ofReal (p i : ℝ) / w i) 1 ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top))]
    exact ENNReal.ofReal_le_ofReal hle
  have hdiv := (min_le_iff.mp hmin).resolve_right (not_le.mpr (ENNReal.ofReal_lt_one.mpr ht'))
  have hmul := (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl hw)).mp hdiv
  have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw)).mp hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h
  refine h.trans_eq ?_
  change t * (w i).toReal = q * (w i).toReal / m * (bhRejections q x).card
  rw [card_bhRejections hq]
  unfold t
  ring

/-- **False discovery rate of Benjamini–Hochberg with fixed unnormalised weights.**
Let $P$ be a measurable vector of $m$ p-values in $[0,1]$ on a probability space. Assume
threshold PRDS on the null set $H_0$ and $\Pr(P_i\le t)\le t$ for each null $i$ and
$t\in[0,1]$. Threshold PRDS means that for each null $i$ and measurable increasing set $D$,
$\Pr(P\in D\mid P_i\le t)$ is nondecreasing in $t$ wherever defined. Fix weights
$w_i\in[0,\infty]$ finite on $H_0$. For $0\le q<1$, applying
Benjamini–Hochberg to the clipped quotients $\min(P_i/w_i,1)$ gives expected false discovery
proportion at most $\sum_{i\in H_0} q w_i/m$. A positive p-value divided by zero clips to one;
$0/0=0$ and division by infinity gives zero. The proportion is the fraction of rejections
that are null, or zero for no rejections. For an empty family the bound is zero.

Source: [N. Ignatiadis, R. Wang and A. Ramdas, *E-values as unnormalized weights in multiple
testing* (Theorems 4.3 and 4.7) (not read; unverified)][ignatiadis2023eweights]. -/
theorem integral_fdp_epBH_le_of_fixed_weights (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Fin m → unitInterval) (hP : Measurable P) (H0 : Finset (Fin m))
    (hdep : IsThresholdPRDSOn μ P H0)
    (hvalid : ∀ i ∈ H0, IsValidPValue μ (fun ω => (P ω i : ℝ)))
    (w : Fin m → ℝ≥0∞) (hw : ∀ i ∈ H0, w i ≠ ∞) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∫ ω, falseDiscoveryProportion H0 (epBHRejections q (P ω) w) ∂μ ≤
      ∑ i ∈ H0, q * (w i).toReal / m := by
  let R := fun p => epBHRejections q p w
  let r := fun p => (R p).card
  let c := fun i => q * (w i).toReal / m
  have hr : Measurable r := by
    simp only [r, R, epBHRejections, card_bhRejections hq]
    exact measurable_bhIndex (Ω := Fin m → unitInterval) (m := m)
      (fun i p => (quotientCombiner (p i) (w i) : ℝ))
      (fun i => measurable_score (measurable_pi_apply i) measurable_const) q
  have ha : Antitone r := by
    intro p p' h
    simp only [r, R, epBHRejections, card_bhRejections hq]
    apply le_bhIndex (bhIndex_le _ _)
    refine (bhIndex_le_numBelow _ _).trans (Finset.card_le_card ?_)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans ?_ (Finset.mem_filter.mp hi).2⟩
    exact ENNReal.toReal_mono (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top))
      (min_le_min (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (h i)) _) le_rfl)
  let S (i : Fin m) (k : ℕ) := {ω | r (P ω) = k + 1 ∧ (P ω i : ℝ) ≤ c i * (k + 1 : ℕ)}
  let g (i : Fin m) (k : ℕ) := (S i k).indicator (fun _ => 1 / ((k + 1 : ℕ) : ℝ))
  have hg (i k) : Integrable (g i k) μ := (integrable_const _).indicator
    ((measurableSet_eq_fun (hr.comp hP) measurable_const).inter
      (measurableSet_le (measurable_subtype_coe.comp hP.eval) measurable_const))
  have hsum (i) : Integrable (fun ω => ∑ k ∈ Finset.range m, g i k ω) μ :=
    integrable_finsetSum _ fun k _ => hg i k
  calc
    _ ≤ ∫ ω, (∑ i ∈ H0, ∑ k ∈ Finset.range m, g i k ω) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => falseDiscoveryProportion_nonneg _ _)
        (integrable_finsetSum _ fun i _ => hsum i) (.of_forall fun ω => ?_)
      simp only [fdp_eq_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hn (k) (_ : k ∈ Finset.range m) : 0 ≤ g i k ω :=
        Set.indicator_nonneg (fun _ _ => by positivity) _
      split_ifs with hj
      · have hpos : 0 < r (P ω) := Finset.card_pos.mpr ⟨i, hj⟩
        have hmax : r (P ω) ≤ m := by simpa using (R (P ω)).card_le_univ
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_range.mpr (show k < m by omega)))
        have ht : (P ω i : ℝ) ≤ c i * r (P ω) := rejection_threshold hq hq' _ _ (hw i hi) hj
        rw [hk] at ht
        have hmem : ω ∈ S i k := ⟨hk, ht⟩
        unfold g
        rw [Set.indicator_of_mem hmem]
        change 1 / max (r (P ω) : ℝ) 1 ≤ _
        rw [hk, max_eq_left (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ (k.succ : ℝ))]
      · exact Finset.sum_nonneg hn
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ => hsum i)]
      exact Finset.sum_le_sum fun i hi => contribution_bound μ hP hdep hi (hvalid i hi)
        hr ha (c := c i) (by unfold c; positivity)

end Domains.Biology.StatisticalGenetics
