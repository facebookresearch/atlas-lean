/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CodonUsageEntropyDeficit
public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.DirichletSubset
import MathlibExt.Probability.Distributions.BetaLogMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected codon-usage entropy under uniform Dirichlet extensions

The affine integral identities below propagate an expected conditional entropy
formula to the expected partition entropy and entropy deficit. The Dirichlet
logarithmic moment and its aggregation over refinement atoms supply that
conditional formula separately. Full refinement atoms are treated as deterministic
normalized weights `1`, rather than as a beta law with a zero second parameter.

The independence hypothesis of `expected_codon_usage_entropy` is retained from the source;
linearity of expectation does not need it. The formula for the discrete partition is derived
here from Corollary 3 of the source by setting `β = 𝒟` as in its equation (5).

## References

* [A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial
  chromosomes according to synonymous codon usage* (§3, Theorem 2, (8), and Corollary 3,
  pp. 6–8; (5), p. 4)][hart2015entropy]
-/

@[expose] public section

namespace WantedExt.Biology.ExpectedCodonUsageEntropyWanted

open MeasureTheory ProbabilityTheory
open Chemistry.FiniteEnsembles (shannonEntropy)
open Domains.Biology.Omics.CodonUsageEntropyDeficit (entropyDeficit entropyDeficit_eq_klDiv)
open scoped BigOperators

private lemma card_enumerated_subset
    {I : Type*} [DecidableEq I] {N : ℕ} {A B : Finset I}
    (e : Fin N ≃ ↥A) (hBA : B ⊆ A) :
    (Finset.univ.filter (fun j => (e j).1 ∈ B)).card = B.card := by
  classical
  refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj k hk h
    exact e.injective (Subtype.ext h)
  · intro i hi
    refine ⟨e.symm ⟨i, hBA hi⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact hi
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hBA hi⟩)

private lemma sum_enumerated_subset
    {I M : Type*} [DecidableEq I] [AddCommMonoid M]
    {N : ℕ} {A B : Finset I} (e : Fin N ≃ ↥A) (hBA : B ⊆ A) (f : I → M) :
    (∑ j ∈ Finset.univ.filter (fun j => (e j).1 ∈ B), f (e j).1) =
      ∑ i ∈ B, f i := by
  classical
  refine Finset.sum_bij (fun j _ => (e j).1) ?_ ?_ ?_ ?_
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj k hk h
    exact e.injective (Subtype.ext h)
  · intro i hi
    refine ⟨e.symm ⟨i, hBA hi⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact hi
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hBA hi⟩)
  · intro j hj
    rfl

private lemma normalized_subset_log_moment
    {I Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {A B : Finset I} (e : Fin (N + 1) ≃ ↥A)
    (hBA : B ⊆ A) (hB : 0 < B.card)
    (q : ℝ) (hq : q ≠ 0) (μ : Measure Ω) (P : Ω → I → ℝ)
    (hPA : ∀ᵐ ω ∂μ, ∑ i ∈ A, P ω i = q)
    (hlaw : ProbabilityTheory.HasLaw (fun ω j => P ω (e j).1 / q)
      (ProbabilityTheory.dirichletMeasure (fun _ : Fin (N + 1) => (1 : ℝ))) μ) :
    let X : Ω → ℝ := fun ω => (∑ i ∈ B, P ω i) / q
    Integrable (fun ω => X ω * Real.log (X ω)) μ ∧
      (∫ ω, X ω * Real.log (X ω) ∂μ) =
        (B.card : ℝ) / A.card * ((harmonic B.card : ℝ) - (harmonic A.card : ℝ)) := by
  classical
  let X : Ω → ℝ := fun ω => (∑ i ∈ B, P ω i) / q
  change Integrable (fun ω => X ω * Real.log (X ω)) μ ∧ _
  by_cases hEq : B = A
  · have hz : (fun ω => X ω * Real.log (X ω)) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hPA] with ω hω
      dsimp only [X]
      rw [hEq, hω, div_self hq, Real.log_one, mul_zero]
    refine ⟨(integrable_zero Ω ℝ μ).congr hz.symm, ?_⟩
    rw [integral_congr_ae hz, integral_zero]
    simp only [hEq, sub_self, mul_zero]
  · have hcard : N + 1 = A.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
    have hlt : B.card < A.card := Finset.card_lt_card (lt_of_le_of_ne hBA hEq)
    let J := Finset.univ.filter (fun j : Fin (N + 1) => (e j).1 ∈ B)
    have hJ : J.card = B.card := card_enumerated_subset e hBA
    have hJ₀ : 0 < J.card := hJ ▸ hB
    have hJ₁ : J.card < N + 1 := by omega
    have hsum : (fun ω => ∑ j ∈ J, P ω (e j).1 / q) = X := by
      funext ω
      simpa only [X, Finset.sum_div] using
        (sum_enumerated_subset e hBA (fun i => P ω i / q))
    have hblock : ProbabilityTheory.HasLaw (fun θ : Fin (N + 1) → ℝ => ∑ j ∈ J, θ j)
        (ProbabilityTheory.betaMeasure (J.card : ℝ) (N + 1 - J.card : ℝ))
        (ProbabilityTheory.dirichletMeasure (fun _ : Fin (N + 1) => (1 : ℝ))) :=
      ⟨(Finset.measurable_sum J (fun j _ => measurable_pi_apply j)).aemeasurable,
        ProbabilityTheory.map_sum_dirichletMeasure_one hJ₀ hJ₁⟩
    have hX := (hblock.fun_comp hlaw).congr
      (Filter.Eventually.of_forall (fun ω => (congrFun hsum ω).symm))
    have hparam : ProbabilityTheory.betaMeasure (J.card : ℝ) (N + 1 - J.card : ℝ) =
        ProbabilityTheory.betaMeasure (B.card : ℝ) ((A.card - B.card : ℕ) : ℝ) := by
      rw [hJ, Nat.cast_sub (Finset.card_le_card hBA)]
      have hc : (N : ℝ) + 1 = A.card := by exact_mod_cast hcard
      rw [hc]
    rw [hparam] at hX
    have hm : 0 < A.card - B.card := Nat.sub_pos_of_lt hlt
    refine ⟨hX.integrable_fun_comp (ProbabilityTheory.integrable_mul_log_betaMeasure
      (Nat.cast_pos.mpr hB) (Nat.cast_pos.mpr hm)), ?_⟩
    have hi := hX.integral_comp Real.continuous_mul_log.aestronglyMeasurable
    rw [ProbabilityTheory.integral_mul_log_betaMeasure_natCast hB hm] at hi
    simpa only [Function.comp_def, ← Nat.cast_add,
      Nat.add_sub_of_le (Finset.card_le_card hBA)] using hi

private lemma sum_aggregates_in_atom
    {I M : Type*} [DecidableEq I] [AddCommMonoid M]
    {s : Finset I} (α β : Finpartition s) (hβα : β ≤ α)
    (A : α.parts) (f : I → M) :
    (∑ B : β.parts with B.1 ⊆ A.1, ∑ i ∈ B.1, f i) = ∑ i ∈ A.1, f i := by
  classical
  let F := β.parts.filter (fun B => B ⊆ A.1)
  have hUnion : F.biUnion id = A.1 := by
    ext i
    constructor
    · intro hi
      obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hB).2 hiB
    · intro hi
      obtain ⟨B, hB, hiB⟩ := β.exists_mem (α.le A.2 hi)
      obtain ⟨A', hA', hBA'⟩ := hβα hB
      have heq : A.1 = A' := α.eq_of_mem_parts A.2 hA' hi (hBA' hiB)
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr
        ⟨hB, by simpa only [heq] using hBA'⟩, hiB⟩
  have hdis : (F : Set (Finset I)).PairwiseDisjoint id := by
    intro B hB C hC hBC
    exact β.disjoint (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hC).1 hBC
  rw [Finset.sum_filter]
  change (∑ B ∈ β.parts.attach,
    if B.1 ⊆ A.1 then ∑ i ∈ B.1, f i else 0) = _
  rw [Finset.sum_attach β.parts
    (fun B : Finset I => if B ⊆ A.1 then ∑ i ∈ B, f i else 0),
    ← Finset.sum_filter]
  change (∑ B ∈ F, ∑ i ∈ B, f i) = _
  calc
    _ = ∑ i ∈ F.biUnion id, f i := (Finset.sum_biUnion hdis).symm
    _ = ∑ i ∈ A.1, f i := by rw [hUnion]

private lemma aggregates_extend
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    {s : Finset I} (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (μ : Measure Ω) (P : Ω → I → ℝ)
    (hP : ∀ᵐ ω ∂μ, (∀ i ∈ s, 0 ≤ P ω i) ∧
      ∀ A : α.parts, ∑ i ∈ A.1, P ω i = q A) :
    ∀ᵐ ω ∂μ, (∀ B : β.parts, 0 ≤ ∑ i ∈ B.1, P ω i) ∧
      ∀ A : α.parts,
        (∑ B : β.parts with B.1 ⊆ A.1, ∑ i ∈ B.1, P ω i) = q A := by
  filter_upwards [hP] with ω hω
  constructor
  · intro B
    exact Finset.sum_nonneg (fun i hi => hω.1 i (β.le B.2 hi))
  · intro A
    rw [sum_aggregates_in_atom α β hβα A (P ω)]
    exact hω.2 A

private lemma aemeasurable_codon_weight
    {I Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {A : Finset I} (e : Fin N ≃ ↥A)
    (q : ℝ) (hq : q ≠ 0) (μ : Measure Ω) (P : Ω → I → ℝ)
    (ν : Measure (Fin N → ℝ))
    (hlaw : ProbabilityTheory.HasLaw (fun ω j => P ω (e j).1 / q) ν μ)
    (i : I) (hi : i ∈ A) : AEMeasurable (fun ω => P ω i) μ := by
  obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
  have hji : (e j).1 = i := congrArg Subtype.val hj
  have hm : AEMeasurable (fun ω => P ω (e j).1 / q) μ :=
    (measurable_pi_apply j).comp_aemeasurable hlaw.aemeasurable
  rw [hji] at hm
  exact (hm.mul_const q).congr
    (Filter.Eventually.of_forall (fun ω => div_mul_cancel₀ (P ω i) hq))

private lemma aemeasurable_aggregates
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    {s : Finset I} (α β : Finpartition s)
    (q : α.parts → ℝ) (hq : ∀ A, q A ≠ 0)
    (μ : Measure Ω) (P : Ω → I → ℝ)
    (n : α.parts → ℕ) (e : ∀ A : α.parts, Fin (n A + 1) ≃ ↥A.1)
    (hdirichlet : ∀ A : α.parts,
      ProbabilityTheory.HasLaw (fun ω j => P ω (e A j).1 / q A)
        (ProbabilityTheory.dirichletMeasure (fun _ : Fin (n A + 1) => (1 : ℝ))) μ) :
    ∀ B : β.parts, AEMeasurable (fun ω => ∑ i ∈ B.1, P ω i) μ := by
  have hPi : ∀ i ∈ s, AEMeasurable (fun ω => P ω i) μ := by
    intro i hi
    obtain ⟨A, hA, hiA⟩ := α.exists_mem hi
    exact aemeasurable_codon_weight (e ⟨A, hA⟩) (q ⟨A, hA⟩) (hq ⟨A, hA⟩)
      μ P _ (hdirichlet ⟨A, hA⟩) i hiA
  intro B
  simpa only [Finset.sum_fn] using
    (Finset.aemeasurable_sum B.1 (fun i hi => hPi i (β.le B.2 hi)))

private lemma integrable_partition_entropy
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    {s : Finset I} (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → β.parts → ℝ)
    (hr : ∀ᵐ ω ∂μ, (∀ B, 0 ≤ r ω B) ∧
      ∀ A : α.parts, ∑ B : β.parts with B.1 ⊆ A.1, r ω B = q A)
    (hm : ∀ B : β.parts, AEMeasurable (fun ω => r ω B) μ) :
    Integrable (fun ω => shannonEntropy (r ω)) μ := by
  have hms : AEMeasurable (fun ω => ∑ B : β.parts, r ω B * Real.log (r ω B)) μ := by
    simpa only [Finset.sum_fn, Pi.mul_apply] using
      (Finset.aemeasurable_sum Finset.univ (fun B _ => (hm B).mul (hm B).log))
  have hmH : AEStronglyMeasurable (fun ω => shannonEntropy (r ω)) μ := by
    refine hms.neg.aestronglyMeasurable.congr ?_
    filter_upwards with ω
    simp only [Pi.neg_apply, shannonEntropy]
  let H := shannonEntropy (entropyDeficit.uniformExtension α β q)
  apply (integrable_const |H| : Integrable (fun _ω : Ω => |H|) μ).mono' hmH
  filter_upwards [hr] with ω hω
  have h := (entropyDeficit_eq_klDiv α β hβα q hq hq1).2.2.2.2
    (r ω) hω.1 hω.2
  have hqH : 0 ≤ shannonEntropy q :=
    Chemistry.FiniteEnsembles.shannonEntropy_nonneg (fun A => (hq A).le) hq1
  have hnonneg : 0 ≤ shannonEntropy (r ω) := by
    have hdelta := h.2.2.1
    have hupper := h.2.2.2.2.1
    linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using
    (h.1.trans (le_abs_self H))

private lemma moment_sum_in_atom
    {I : Type*} [DecidableEq I] {s : Finset I}
    (α β : Finpartition s) (hβα : β ≤ α) (A : α.parts) :
    (∑ B : β.parts with B.1 ⊆ A.1,
      (B.1.card : ℝ) / A.1.card * ((harmonic B.1.card : ℝ) - (harmonic A.1.card : ℝ))) =
      (∑ B : β.parts with B.1 ⊆ A.1,
        (B.1.card : ℝ) * (harmonic B.1.card : ℝ)) / A.1.card -
          (harmonic A.1.card : ℝ) := by
  classical
  have hs : (∑ B : β.parts with B.1 ⊆ A.1, (B.1.card : ℝ)) = A.1.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      (sum_aggregates_in_atom α β hβα A (fun _ => (1 : ℝ)))
  have hA : (A.1.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (α.nonempty_of_mem_parts A.2))).ne'
  simp_rw [mul_sub, div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.sum_mul, hs]
  field_simp

private lemma expected_conditional_entropy
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    {s : Finset I} (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → I → ℝ)
    (hP : ∀ᵐ ω ∂μ, (∀ i ∈ s, 0 ≤ P ω i) ∧
      (∑ i ∈ s, P ω i = 1) ∧ ∀ A : α.parts, ∑ i ∈ A.1, P ω i = q A)
    (n : α.parts → ℕ) (e : ∀ A : α.parts, Fin (n A + 1) ≃ ↥A.1)
    (hdirichlet : ∀ A : α.parts,
      ProbabilityTheory.HasLaw (fun ω j => P ω (e A j).1 / q A)
        (ProbabilityTheory.dirichletMeasure (fun _ : Fin (n A + 1) => (1 : ℝ))) μ) :
    let r : Ω → β.parts → ℝ := fun ω B => ∑ i ∈ B.1, P ω i
    (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) =
      (∑ A : α.parts, q A * (harmonic A.1.card : ℝ)) -
        ∑ A : α.parts, q A / (A.1.card : ℝ) *
          ∑ B : β.parts with B.1 ⊆ A.1, (B.1.card : ℝ) * (harmonic B.1.card : ℝ) := by
  classical
  let r : Ω → β.parts → ℝ := fun ω B => ∑ i ∈ B.1, P ω i
  let g (A : α.parts) (B : β.parts) : Ω → ℝ :=
    fun ω => r ω B / q A * Real.log (r ω B / q A)
  change (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) = _
  have hr := aggregates_extend α β hβα q μ P
    (hP.mono (fun ω hω => ⟨hω.1, hω.2.2⟩))
  have hM (A : α.parts) (B : β.parts) (hBA : B.1 ⊆ A.1) :
      Integrable (g A B) μ ∧ (∫ ω, g A B ω ∂μ) =
        (B.1.card : ℝ) / A.1.card *
          ((harmonic B.1.card : ℝ) - (harmonic A.1.card : ℝ)) := by
    exact normalized_subset_log_moment (e A) hBA (Finset.card_pos.mpr (β.nonempty_of_mem_parts B.2))
      (q A) (hq A).ne' μ P (hP.mono (fun ω hω => hω.2.2 A)) (hdirichlet A)
  have hinner (A : α.parts) :
      Integrable (fun ω => ∑ B : β.parts with B.1 ⊆ A.1, g A B ω) μ :=
    integrable_finsetSum _ (fun B hB => (hM A B (Finset.mem_filter.mp hB).2).1)
  have hae : (fun ω => shannonEntropy (r ω) - shannonEntropy q) =ᵐ[μ]
      (fun ω => -∑ A : α.parts, q A * ∑ B : β.parts with B.1 ⊆ A.1, g A B ω) := by
    filter_upwards [hr] with ω hω
    exact ((entropyDeficit_eq_klDiv α β hβα q hq hq1).2.2.2.2
      (r ω) hω.1 hω.2).2.1
  rw [integral_congr_ae hae, integral_neg]
  calc
    _ = -∑ A : α.parts, q A * ∑ B : β.parts with B.1 ⊆ A.1, ∫ ω, g A B ω ∂μ := by
      congr 1
      rw [integral_finsetSum Finset.univ (fun A _ => (hinner A).const_mul (q A))]
      apply Finset.sum_congr rfl
      intro A _
      rw [integral_const_mul,
        integral_finsetSum _ (fun B hB => (hM A B (Finset.mem_filter.mp hB).2).1)]
    _ = -∑ A : α.parts, q A * ∑ B : β.parts with B.1 ⊆ A.1,
        (B.1.card : ℝ) / A.1.card *
          ((harmonic B.1.card : ℝ) - (harmonic A.1.card : ℝ)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro A _
      congr 1
      apply Finset.sum_congr rfl
      intro B hB
      exact (hM A B (Finset.mem_filter.mp hB).2).2
    _ = _ := by
      have hlocal (A : α.parts) :
          -(q A * ∑ B : β.parts with B.1 ⊆ A.1,
            (B.1.card : ℝ) / A.1.card *
              ((harmonic B.1.card : ℝ) - (harmonic A.1.card : ℝ))) =
          q A * (harmonic A.1.card : ℝ) - q A / (A.1.card : ℝ) *
            ∑ B : β.parts with B.1 ⊆ A.1,
              (B.1.card : ℝ) * (harmonic B.1.card : ℝ) := by
        rw [moment_sum_in_atom α β hβα A]
        ring
      rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl (fun A _ => hlocal A),
        Finset.sum_sub_distrib]

private lemma expected_statistics_of_conditional_entropy
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    {s : Finset I} (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → β.parts → ℝ)
    (hr : ∀ᵐ ω ∂μ, (∀ B, 0 ≤ r ω B) ∧
      ∀ A : α.parts, ∑ B : β.parts with B.1 ⊆ A.1, r ω B = q A)
    (hint : Integrable (fun ω => shannonEntropy (r ω)) μ)
    (C R : ℝ)
    (hcond : (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) = C - R) :
    (∫ ω, shannonEntropy (r ω) ∂μ) = shannonEntropy q + C - R ∧
    (∫ ω, entropyDeficit α β q (r ω) ∂μ) =
      (∑ A : α.parts, q A * Real.log (entropyDeficit.atomCount β A.1)) - C + R := by
  have hconst : (∫ _ω : Ω, shannonEntropy q ∂μ) = shannonEntropy q := by simp
  have hsub : (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) =
      (∫ ω, shannonEntropy (r ω) ∂μ) - shannonEntropy q := by
    rw [integral_sub hint (integrable_const _), hconst]
  have hpart : (∫ ω, shannonEntropy (r ω) ∂μ) = shannonEntropy q + C - R := by
    rw [hsub] at hcond
    linarith
  refine ⟨hpart, ?_⟩
  let U : ℝ := ∑ A : α.parts, q A * Real.log (entropyDeficit.atomCount β A.1)
  have hae : (fun ω => entropyDeficit α β q (r ω)) =ᵐ[μ]
      (fun ω => U - (shannonEntropy (r ω) - shannonEntropy q)) := by
    filter_upwards [hr] with ω hω
    exact ((entropyDeficit_eq_klDiv α β hβα q hq hq1).2.2.2.2
      (r ω) hω.1 hω.2).2.2.1
  rw [integral_congr_ae hae]
  have hcond_int : Integrable (fun ω => shannonEntropy (r ω) - shannonEntropy q) μ :=
    hint.sub (integrable_const (shannonEntropy q))
  change (∫ ω, U - (shannonEntropy (r ω) - shannonEntropy q) ∂μ) = U - C + R
  calc
    _ = (∫ _ω : Ω, U ∂μ) - (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) :=
      integral_sub (integrable_const U) hcond_int
    _ = U - C + R := by
      have hU : (∫ _ω : Ω, U ∂μ) = U := by simp
      rw [hU, hcond]
      ring

section DiscretePartition

open Finset
open Domains.Biology.Omics.CodonUsageEntropyDeficit (entropyDeficit)

variable {I : Type*} [DecidableEq I] {s : Finset I}

-- The atoms of the discrete partition `⊥` of `s` are the singletons `{a}`, `a ∈ s`: a subset `A`
-- of `s` contains `#A` of them.
private lemma atomCount_bot {A : Finset I} (hA : A ⊆ s) :
    entropyDeficit.atomCount (⊥ : Finpartition s) A = A.card := by
  rw [entropyDeficit.atomCount]
  refine (card_bij (fun a ha => ⟨{a}, Finpartition.mem_bot_iff.2 ⟨a, hA ha, rfl⟩⟩)
    (fun a ha => ?_) (fun a _ b _ h => ?_) (fun B hB => ?_)).symm
  · simpa using ha
  · simpa using congrArg Subtype.val h
  · obtain ⟨a, -, ha⟩ := Finpartition.mem_bot_iff.1 B.2
    have hBA := (mem_filter.1 hB).2
    rw [← ha, singleton_subset_iff] at hBA
    exact ⟨a, hBA, Subtype.ext ha⟩

-- Each atom of `⊥` has one element, and `H₁ = 1`, so each term below is `1`.
private lemma sum_card_mul_harmonic_bot {A : Finset I} (hA : A ⊆ s) :
    ∑ B : (⊥ : Finpartition s).parts with B.1 ⊆ A, (B.1.card : ℝ) * (harmonic B.1.card : ℝ) =
      A.card := by
  have hcard (B : (⊥ : Finpartition s).parts) : B.1.card = 1 := by
    obtain ⟨a, -, ha⟩ := Finpartition.mem_bot_iff.1 B.2
    rw [← ha, card_singleton]
  have hH : (harmonic 1 : ℝ) = 1 := by
    rw [harmonic_succ, harmonic_zero]
    norm_num
  simp only [hcard, Nat.cast_one, hH, mul_one, sum_const, nsmul_eq_mul]
  exact_mod_cast atomCount_bot hA

-- With `β = ⊥`, the lets `U`, `C`, `R` of the expected-entropy theorem satisfy
-- `U - C + R = ∑_A q_A (log |A| - H_{|A|} + 1)`, for arbitrary weights `q`.
private lemma deficit_closedForm_bot (α : Finpartition s) (q : α.parts → ℝ) :
    (∑ A : α.parts, q A * Real.log (entropyDeficit.atomCount (⊥ : Finpartition s) A.1)) -
        (∑ A : α.parts, q A * (harmonic A.1.card : ℝ)) +
        (∑ A : α.parts, q A / (A.1.card : ℝ) *
          ∑ B : (⊥ : Finpartition s).parts with B.1 ⊆ A.1,
            (B.1.card : ℝ) * (harmonic B.1.card : ℝ)) =
      ∑ A : α.parts, q A * (Real.log (A.1.card : ℝ) - (harmonic A.1.card : ℝ) + 1) := by
  have hcount (A : α.parts) := atomCount_bot (α.le A.2)
  have hsum (A : α.parts) := sum_card_mul_harmonic_bot (α.le A.2)
  simp only [hcount, hsum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  have hne : (A.1.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_pos.2 (α.nonempty_of_mem_parts A.2)).ne'
  rw [div_mul_cancel₀ _ hne]
  ring

end DiscretePartition

/-- **Expected codon-usage entropy under uniform Dirichlet extensions.** Let `α` be the
amino-acid partition of a finite codon set `s`, let `β ≤ α` refine it, and let `q` be positive
amino-acid weights summing to one. Under the probability measure `μ`, the random codon
weights `P` are almost surely a distribution extending `q`. Independently across atoms `A`,
the normalized within-atom vector has the all-ones Dirichlet law. `HasLaw` includes almost
everywhere measurability. The bijections `e A` enumerate every codon in `A` by
`Fin (n A + 1)`; thus `n A + 1 = |A|`, including singleton atoms with `n A = 0`.

Let `r` aggregate codon weights over the atoms of `β`, let
`C = ∑ A, q A * harmonic |A|`,
`R = ∑ A, (q A / |A|) * ∑ B ⊆ A, |B| * harmonic |B|`, and
`U = ∑ A, q A * log (entropyDeficit.atomCount β A)`.
The expected conditional entropy is `C - R`, the expected partition entropy is
`shannonEntropy q + C - R`, and the expected entropy deficit is `U - C + R`.
For the discrete partition `β = ⊥`, the expected deficit is
`∑ A, q A * (log |A| - harmonic |A| + 1)`.
All entropies use natural logarithms and are measured in nats. The deficit uses the existing
uniform extension over `β`-atoms, and `atomCount` counts those atoms, not codons.

Source: A. Hart and S. Martínez, "An entropy-based technique for classifying bacterial
chromosomes according to synonymous codon usage", arXiv:1510.04180 (2015), Section 3,
Theorem 2 and Corollary 3. https://doi.org/10.48550/arXiv.1510.04180 -/
theorem expected_codon_usage_entropy
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    (s : Finset I) (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → I → ℝ)
    (hP : ∀ᵐ ω ∂μ,
      (∀ i ∈ s, 0 ≤ P ω i) ∧ (∑ i ∈ s, P ω i = 1) ∧
        ∀ A : α.parts, ∑ i ∈ A.1, P ω i = q A)
    (n : α.parts → ℕ) (e : ∀ A : α.parts, Fin (n A + 1) ≃ ↥A.1)
    (hdirichlet : ∀ A : α.parts,
      HasLaw (fun ω j => P ω (e A j).1 / q A)
        (dirichletMeasure (fun _ : Fin (n A + 1) => (1 : ℝ))) μ)
    (hindep : iIndepFun (fun (A : α.parts) ω j => P ω (e A j).1 / q A) μ) :
    let r : Ω → β.parts → ℝ := fun ω B => ∑ i ∈ B.1, P ω i
    let C : ℝ := ∑ A : α.parts, q A * (harmonic A.1.card : ℝ)
    let R : ℝ := ∑ A : α.parts, q A / (A.1.card : ℝ) *
      ∑ B : β.parts with B.1 ⊆ A.1, (B.1.card : ℝ) * (harmonic B.1.card : ℝ)
    let U : ℝ := ∑ A : α.parts, q A * Real.log (entropyDeficit.atomCount β A.1)
    (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) = C - R ∧
    (∫ ω, shannonEntropy (r ω) ∂μ) = shannonEntropy q + C - R ∧
    (∫ ω, entropyDeficit α β q (r ω) ∂μ) = U - C + R ∧
    (β = ⊥ → (∫ ω, entropyDeficit α β q (r ω) ∂μ) =
      ∑ A : α.parts, q A * (Real.log (A.1.card : ℝ) - (harmonic A.1.card : ℝ) + 1)) := by
  let _ := hindep
  intro r C R U
  have hr := aggregates_extend α β hβα q μ P
    (hP.mono (fun ω hω => ⟨hω.1, hω.2.2⟩))
  have hm := aemeasurable_aggregates α β q (fun A => (hq A).ne') μ P n e hdirichlet
  have hint := integrable_partition_entropy α β hβα q hq hq1 μ r hr hm
  have hcond := expected_conditional_entropy α β hβα q hq hq1 μ P hP n e hdirichlet
  have hstats := expected_statistics_of_conditional_entropy α β hβα q hq hq1 μ r
    hr hint C R hcond
  refine ⟨hcond, hstats.1, hstats.2, ?_⟩
  intro hβ
  rw [hstats.2]
  subst β
  exact deficit_closedForm_bot α q

end WantedExt.Biology.ExpectedCodonUsageEntropyWanted
