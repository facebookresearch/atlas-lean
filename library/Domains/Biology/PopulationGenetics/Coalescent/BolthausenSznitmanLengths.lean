/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.Probability.ClassicalLimitTheorems
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.Gamma

/-!
# Total, internal and external lengths of the Bolthausen–Sznitman coalescent

The Bolthausen–Sznitman coalescent is the Λ-coalescent with `Λ` uniform on `[0, 1]` (`volume`
on `unitInterval`): while there are `b` blocks, each particular set of `k ≥ 2` of them merges at
rate `(k - 2)! (b - k)! / (b - 1)!`. For a sample of `n` genes, `I⁽ⁿ⁾` and `E⁽ⁿ⁾` are the internal
and external branch lengths (`internalLength`, `externalLength`) of its genealogy, and `L⁽ⁿ⁾` is
their sum. This module proves the limits of Kersting, Pardo and Siri-Jégousse for `I⁽ⁿ⁾`, for
`E⁽ⁿ⁾`, and for the numbers of mutations on the internal and on the external branches when
mutations fall on the tree at rate `μ ≥ 0` per unit branch length (`mutationMeasure`).

## Main results

* `WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsWanted.`
  `tendsto_internalLength_externalLength`: there is a probability measure `ν` on `ℝ` with
  characteristic function `exp (-(π / 2) |θ| + iθ log |θ|)` such that `(log n)² / n · I⁽ⁿ⁾ → 1` in
  probability, `(log n)² / n · E⁽ⁿ⁾ - log n - log log n → Z - 1` in distribution for `Z` of law
  `ν`, and the numbers of internal and external mutations have the corresponding limits `μ` and
  `μ (Z - 1)`.

## Proof

The source deduces its Corollary 1 from its Theorem 1 and the limit law of `L⁽ⁿ⁾` of Drmota,
Iksanov, Möhle and Rösler (2007). Here that limit law is proved as well, by the same method as the
limit of `I⁽ⁿ⁾`.

* *One merger.* For a set `A` of blocks, the first two factorial moments of the number of blocks
  of `A` that take part in the next merger are explicit. They give the expected change, and the
  expected squared change, of the number of blocks and of the number of internal blocks.
* *First-step analysis.* The exponential functional `E[exp (z ℓ)]` of a branch length `ℓ`, for
  `Re z ≤ 0`, solves a linear system indexed by the partitions. A maximum principle bounds its
  distance to an approximate solution `B` by any function `G` that bounds `‖1 - B‖` at one block
  and whose expected decrease at each merger dominates the defect of `B`.
* *Internal length.* With `l = log n`, `y` internal blocks and `b` blocks, the approximate
  solution is `exp (-x (y / l + b / l²))`. This gives the limit `exp (-r)` of the Laplace transform
  of `(log n)² / n · I⁽ⁿ⁾` at `r ≥ 0`; its values at `r = 1` and `r = 2` give convergence in
  probability to `1`.
* *Total length.* The approximate solution is `exp (-w b)`, where `w` is chosen from the expansion
  at `z = 1` of the series `∑ zⁱ⁺¹ / ((i + 1) (i + 2))` on the unit circle. This gives the limit of
  the characteristic functions of `(log n)² / n · L⁽ⁿ⁾ - log n - log log n`. The limit is
  continuous, so by Lévy's continuity theorem it is the characteristic function of a law `ν`.
* *External length and mutations.* `E⁽ⁿ⁾ = L⁽ⁿ⁾ - I⁽ⁿ⁾` almost surely, and Chebyshev's inequality
  with `E[L⁽ⁿ⁾] ≤ 2 n` shows that the mutation counts are close to their conditional means.

Sources: G. Kersting, J. C. Pardo and A. Siri-Jégousse, "Total internal and external lengths of the
Bolthausen-Sznitman coalescent", J. Appl. Probab. 51A (2014), 73–86, Theorem 1, Corollary 1 and
Proposition 2 (preprint arXiv:1302.1463: Theorem 1.1, Corollary 1.2 and Proposition 3.1); M.
Drmota, A. Iksanov, M. Möhle and U. Rösler, "Asymptotic results concerning the total branch length
of the Bolthausen–Sznitman coalescent", Stochastic Process. Appl. 117 (2007), 1404–1421.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology unitInterval
open scoped NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open Finset (univ powerset powersetCard range Icc sum_congr mem_filter mem_powerset)

/-! ### Jump probabilities of the genealogy -/

variable {n : ℕ}

/-- The jump probabilities of the Bolthausen–Sznitman coalescent. -/
private noncomputable def jp (π ρ : SamplePartition n) : ℝ :=
  ctmcJumpMatrix (rateMatrix volume n) π ρ

private lemma jp_nonneg (π ρ : SamplePartition n) : 0 ≤ jp π ρ :=
  (isRateMatrix_rateMatrix volume n).ctmcJumpMatrix_nonneg π ρ

private lemma sum_jp (π : SamplePartition n) : ∑ ρ, jp π ρ = 1 :=
  (isRateMatrix_rateMatrix volume n).sum_ctmcJumpMatrix π

private lemma rate_self {π : SamplePartition n} (hb : 1 ≤ π.parts.card) :
    -rateMatrix volume n π π = (π.parts.card : ℝ) - 1 := by
  rw [rateMatrix_self, neg_neg, totalMergerRate_volume hb]

private lemma jp_eq {π : SamplePartition n} (hb : 2 ≤ π.parts.card) (ρ : SamplePartition n)
    [Decidable (IsMultiMerge π ρ)] :
    jp π ρ = if IsMultiMerge π ρ then
      mergerRate volume π.parts.card (π.parts.card + 1 - ρ.parts.card) /
        ((π.parts.card : ℝ) - 1) else 0 := by
  have h1 := rate_self (π := π) (by omega)
  have hb' : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hb
  have h0 : rateMatrix volume n π π ≠ 0 := fun h => by rw [h] at h1; linarith
  unfold jp ctmcJumpMatrix
  rw [ite_eq_right h0, h1]
  by_cases h : π = ρ
  · subst h
    have : ¬ IsMultiMerge π π := fun h => by simp [IsMultiMerge] at h
    simp [this]
  · simp only [h, ite_false, rateMatrix, Matrix.of_apply]
    split_ifs <;> simp

private lemma card_lt_of_isMultiMerge {π ρ : SamplePartition n} (h : IsMultiMerge π ρ) :
    ρ.parts.card < π.parts.card := by
  obtain ⟨C, hC⟩ := Finset.card_eq_one.1 h.2
  obtain ⟨hK, hne, h2, -, hQ⟩ := Finpartition.eq_mergeParts h.1 hC
  have := Finpartition.card_mergeParts hK hne h2
  rw [← hQ] at this
  omega

private lemma jp_eq_zero {π ρ : SamplePartition n} (hb : 2 ≤ π.parts.card)
    (h : π.parts.card ≤ ρ.parts.card) : jp π ρ = 0 := by
  classical
  rw [jp_eq hb, ite_eq_right fun h' => absurd (card_lt_of_isMultiMerge h') (by omega)]

private lemma one_le_card_parts (hn : 0 < n) (π : SamplePartition n) : 1 ≤ π.parts.card := by
  have instLocalAuto1 : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.card_pos.2 (π.parts_nonempty (Finset.univ_nonempty.ne_empty))

/-! ### Moments of one merger -/

/-- The internal blocks of a partition. -/
private def ib (π : SamplePartition n) : Finset (Finset (Fin n)) := {B ∈ π.parts | 2 ≤ B.card}

/-- The jump probability of merging one given set of `k` of `b` blocks. -/
private noncomputable def wt (b k : ℕ) : ℝ := mergerRate volume b k / ((b : ℝ) - 1)

/-- The partition in which the blocks of `K` are merged. -/
private noncomputable def mp (π : SamplePartition n) (K : Finset (Finset (Fin n))) :
    SamplePartition n :=
  if h : K ⊆ π.parts ∧ 2 ≤ K.card then
    Finpartition.mergeParts π K h.1 (Finset.card_pos.1 (zero_lt_two.trans_le h.2)) else π

private lemma card_mp {π : SamplePartition n} {K : Finset (Finset (Fin n))}
    (hK : K ⊆ π.parts) (h2 : 2 ≤ K.card) :
    (mp π K).parts.card + K.card = π.parts.card + 1 := by
  rw [mp, dite_eq_left ⟨hK, h2⟩]
  exact Finpartition.card_mergeParts hK _ h2

private lemma card_ib_mp {π : SamplePartition n} {K : Finset (Finset (Fin n))}
    (hK : K ⊆ π.parts) (h2 : 2 ≤ K.card) :
    (ib (mp π K)).card + (ib π ∩ K).card = (ib π).card + 1 := by
  have hne : K.Nonempty := Finset.card_pos.1 (zero_lt_two.trans_le h2)
  have h3 : (mp π K).parts = insert (K.sup id) (π.parts \ K) := by
    rw [mp, dite_eq_left ⟨hK, h2⟩]
    rfl
  have h4 : 2 ≤ (K.sup id).card := by
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 h2
    have hd : Disjoint A B := π.disjoint (hK hA) (hK hB) hAB
    have hsub : A ∪ B ⊆ K.sup id :=
      Finset.union_subset (Finset.le_sup (f := id) hA) (Finset.le_sup (f := id) hB)
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at h5
    have h6 := Finset.card_pos.2 (π.nonempty_of_mem_parts (hK hA))
    have h7 := Finset.card_pos.2 (π.nonempty_of_mem_parts (hK hB))
    omega
  have h5 : ib (mp π K) = insert (K.sup id) (ib π \ K) := by
    ext B
    simp only [ib, h3, mem_filter, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h.1, h'⟩, h.2⟩
    · rintro (rfl | h)
      · exact ⟨Or.inl rfl, h4⟩
      · exact ⟨Or.inr ⟨h.1.1, h.2⟩, h.1.2⟩
  have h6 : K.sup id ∉ ib π \ K := fun h =>
    Finpartition.sup_notMem_parts hK h2 (mem_filter.1 (Finset.mem_sdiff.1 h).1).1
  rw [h5, Finset.card_insert_of_notMem h6]
  have := Finset.card_sdiff_add_card_inter (ib π) K
  omega

/-- The sets of blocks that can merge. -/
private def ms (π : SamplePartition n) : Finset (Finset (Finset (Fin n))) :=
  {K ∈ π.parts.powerset | 2 ≤ K.card}

/-- An expectation over one jump is a sum over the merging sets of blocks. -/
private lemma sum_jp_mul {E : Type*} [AddCommGroup E] [Module ℝ E] {π : SamplePartition n}
    (hb : 2 ≤ π.parts.card) (f : SamplePartition n → E) :
    ∑ ρ, jp π ρ • f ρ = ∑ K ∈ ms π, wt π.parts.card K.card • f (mp π K) := by
  classical
  have h1 : ∑ ρ, jp π ρ • f ρ = ∑ ρ ∈ univ.filter (IsMultiMerge π),
      (mergerRate volume π.parts.card (π.parts.card + 1 - ρ.parts.card) /
        ((π.parts.card : ℝ) - 1)) • f ρ := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun ρ _ => ?_
    rw [jp_eq hb]
    split_ifs <;> simp
  rw [h1, sum_isMultiMerge_eq_sum_mergeParts, ms, ← Finset.sum_attach (Finset.filter _ _)]
  refine sum_congr rfl fun K _ => ?_
  obtain ⟨hK, h2⟩ := mem_filter.1 K.2
  have hK' := mem_powerset.1 hK
  have h3 : mp π K.1 = Finpartition.mergeParts π K.1 hK'
      (Finset.card_pos.1 (zero_lt_two.trans_le h2)) := by
    rw [mp, dite_eq_left ⟨hK', h2⟩]
  have h4 := card_mp hK' h2
  rw [← h3, wt, show π.parts.card + 1 - (mp π K.1).parts.card = K.1.card by omega]

/-- Summing over the merging sets that contain a given set `T` of at most two blocks. -/
private lemma sum_ms_subset {E : Type*} [AddCommGroup E] {π : SamplePartition n}
    {T : Finset (Finset (Fin n))} (hT : T ⊆ π.parts) (hT2 : T.card ≤ 2) (F : ℕ → E) :
    ∑ K ∈ (ms π).filter (T ⊆ ·), F K.card =
      ∑ k ∈ Icc 2 π.parts.card, (π.parts.card - T.card).choose (k - T.card) • F k := by
  have hmaps : ∀ K ∈ (ms π).filter (T ⊆ ·), K.card ∈ Icc 2 π.parts.card := fun K hK => by
    obtain ⟨hK1, hK2⟩ := mem_filter.1 (mem_filter.1 hK).1
    exact Finset.mem_Icc.2 ⟨hK2, Finset.card_le_card (mem_powerset.1 hK1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  rw [← Finset.card_filter_powersetCard_subset T π.parts k hT (hT2.trans hk1), ← Finset.sum_const]
  refine Finset.sum_congr ?_ fun K hK => ?_
  · ext K
    simp only [ms, mem_filter, mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, h3⟩
      exact ⟨⟨⟨h1, h4 ▸ hk1⟩, h3⟩, h4⟩
  · rw [(Finset.mem_powersetCard.1 (mem_filter.1 hK).1).2]

private lemma sum_Icc_two {E : Type*} [AddCommMonoid E] (F : ℕ → E) (c : ℕ) :
    ∑ k ∈ Icc 2 (c + 1), F k = ∑ i ∈ range c, F (i + 2) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private lemma wt_eq {c i : ℕ} (hi : i < c) :
    wt (c + 1) (i + 2) = ((i.factorial * (c - 1 - i).factorial : ℕ) : ℝ) / (c.factorial * c) := by
  rw [wt, mergerRate_volume (by omega) (by omega), show i + 2 - 2 = i by omega,
    show c + 1 - (i + 2) = c - 1 - i by omega, show c + 1 - 1 = c by omega, div_div]
  push_cast
  ring_nf

private lemma choose_mul_wt {c i : ℕ} (hi : i < c) :
    ((c + 1).choose (i + 2) : ℝ) * wt (c + 1) (i + 2) =
      (c + 1) / (c * ((i + 1) * (i + 2))) ∧
    (c.choose (i + 1) : ℝ) * wt (c + 1) (i + 2) = 1 / (c * (i + 1)) ∧
    ((c - 1).choose i : ℝ) * wt (c + 1) (i + 2) = 1 / (c * c) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = i + j + 1 := ⟨c - i - 1, by omega⟩
  rw [wt_eq hi, Nat.cast_choose ℝ (show i + 2 ≤ i + j + 1 + 1 by omega),
    Nat.cast_choose ℝ (show i + 1 ≤ i + j + 1 by omega),
    Nat.cast_choose ℝ (show i ≤ i + j + 1 - 1 by omega),
    show i + j + 1 + 1 - (i + 2) = j by omega, show i + j + 1 - (i + 1) = j by omega,
    show i + j + 1 - 1 = i + j by omega, show i + j - i = j by omega]
  have h1 : ((i.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : (((i + j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.factorial_succ]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
  · field_simp

/-- The harmonic numbers, as real numbers. -/
private noncomputable def hs (m : ℕ) : ℝ := (harmonic m : ℚ)

private lemma hs_eq (m : ℕ) : hs m = ∑ i ∈ range m, 1 / ((i : ℝ) + 1) := by
  simp [hs, harmonic]

private lemma sum_ms_one {π : SamplePartition n} (hb : 2 ≤ π.parts.card)
    {B : Finset (Fin n)} (hB : B ∈ π.parts) :
    ∑ K ∈ (ms π).filter (({B} : Finset (Finset (Fin n))) ⊆ ·), wt π.parts.card K.card =
      hs (π.parts.card - 1) / ((π.parts.card : ℝ) - 1) := by
  rw [sum_ms_subset (Finset.singleton_subset_iff.2 hB) (by simp) (fun k => wt π.parts.card k)]
  obtain ⟨c, hc⟩ : ∃ c, π.parts.card = c + 1 := ⟨π.parts.card - 1, by omega⟩
  rw [hc, sum_Icc_two, Finset.card_singleton, hs_eq, Finset.sum_div]
  refine sum_congr (by simp) fun i hi => ?_
  have hi' : i < c := by simpa using hi
  rw [nsmul_eq_mul, show c + 1 - 1 = c by omega, show i + 2 - 1 = i + 1 by omega,
    (choose_mul_wt hi').2.1]
  push_cast
  rw [add_sub_cancel_right, div_div, mul_comm]

private lemma sum_ms_two {π : SamplePartition n} (hb : 2 ≤ π.parts.card)
    {B C : Finset (Fin n)} (hB : B ∈ π.parts) (hC : C ∈ π.parts) (hBC : B ≠ C) :
    ∑ K ∈ (ms π).filter (({B, C} : Finset (Finset (Fin n))) ⊆ ·), wt π.parts.card K.card =
      1 / ((π.parts.card : ℝ) - 1) := by
  rw [sum_ms_subset (Finset.insert_subset hB (Finset.singleton_subset_iff.2 hC))
    (Finset.card_le_two) (fun k => wt π.parts.card k)]
  obtain ⟨c, hc⟩ : ∃ c, π.parts.card = c + 1 := ⟨π.parts.card - 1, by omega⟩
  have hc0 : (c : ℝ) ≠ 0 := by
    have : c ≠ 0 := by omega
    exact_mod_cast this
  rw [hc, sum_Icc_two, Finset.card_pair hBC]
  have : ∀ i ∈ range c, (c + 1 - 2).choose (i + 2 - 2) • wt (c + 1) (i + 2) =
      1 / ((c : ℝ) * c) := fun i hi => by
    rw [nsmul_eq_mul, show c + 1 - 2 = c - 1 by omega, show i + 2 - 2 = i by omega,
      (choose_mul_wt (Finset.mem_range.1 hi)).2.2]
  rw [sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [add_sub_cancel_right]
  field_simp

/-- The mean number of blocks of `A` that merge. -/
private lemma sum_ms_card {π : SamplePartition n} (hb : 2 ≤ π.parts.card)
    {A : Finset (Finset (Fin n))} (hA : A ⊆ π.parts) :
    ∑ K ∈ ms π, wt π.parts.card K.card * ((A ∩ K).card : ℝ) =
      A.card * (hs (π.parts.card - 1) / ((π.parts.card : ℝ) - 1)) := by
  have h1 : ∀ K ∈ ms π, wt π.parts.card K.card * ((A ∩ K).card : ℝ) =
      ∑ B ∈ A, if ({B} : Finset (Finset (Fin n))) ⊆ K then wt π.parts.card K.card else 0 :=
    fun K _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext B
      simp
  rw [sum_congr rfl h1, Finset.sum_comm]
  rw [sum_congr rfl fun B hB => by rw [← Finset.sum_filter, sum_ms_one hb (hA hB)]]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The second factorial moment of the number of blocks of `A` that merge. -/
private lemma sum_ms_card_sq {π : SamplePartition n} (hb : 2 ≤ π.parts.card)
    {A : Finset (Finset (Fin n))} (hA : A ⊆ π.parts) :
    ∑ K ∈ ms π, wt π.parts.card K.card * (((A ∩ K).card : ℝ) * (((A ∩ K).card : ℝ) - 1)) =
      A.card * ((A.card : ℝ) - 1) / ((π.parts.card : ℝ) - 1) := by
  have hoff : ∀ S : Finset (Finset (Fin n)), (S.card : ℝ) * ((S.card : ℝ) - 1) =
      (S.offDiag.card : ℝ) := fun S => by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  have h1 : ∀ K ∈ ms π, wt π.parts.card K.card * (((A ∩ K).card : ℝ) *
      (((A ∩ K).card : ℝ) - 1)) = ∑ p ∈ A.offDiag,
        if ({p.1, p.2} : Finset (Finset (Fin n))) ⊆ K then wt π.parts.card K.card else 0 :=
    fun K _ => by
      rw [hoff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext p
      simp only [Finset.mem_offDiag, Finset.mem_inter, mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      tauto
  rw [sum_congr rfl h1, Finset.sum_comm]
  rw [sum_congr rfl fun p hp => by
    rw [← Finset.sum_filter, sum_ms_two hb (hA (Finset.mem_offDiag.1 hp).1)
      (hA (Finset.mem_offDiag.1 hp).2.1) (Finset.mem_offDiag.1 hp).2.2]]
  rw [Finset.sum_const, nsmul_eq_mul, ← hoff, mul_one_div]

/-! ### Expected drifts -/

/-- The expectation of `f` after one jump. -/
private noncomputable def P (π : SamplePartition n) (f : SamplePartition n → ℝ) : ℝ :=
  ∑ ρ, jp π ρ * f ρ

private lemma P_add (π : SamplePartition n) (f g : SamplePartition n → ℝ) :
    P π (fun ρ => f ρ + g ρ) = P π f + P π g := by
  simp only [P, mul_add, Finset.sum_add_distrib]

private lemma P_mul (π : SamplePartition n) (a : ℝ) (f : SamplePartition n → ℝ) :
    P π (fun ρ => a * f ρ) = a * P π f := by
  simp only [P, Finset.mul_sum]
  exact sum_congr rfl fun ρ _ => by ring

private lemma P_const (π : SamplePartition n) (a : ℝ) : P π (fun _ => a) = a := by
  simp only [P, ← Finset.sum_mul, sum_jp, one_mul]

private lemma P_eq {π : SamplePartition n} (hb : 2 ≤ π.parts.card) (f : SamplePartition n → ℝ) :
    P π f = ∑ K ∈ ms π, wt π.parts.card K.card * f (mp π K) := by
  simpa [P] using sum_jp_mul hb f

private lemma wt_nonneg {b : ℕ} (hb : 1 ≤ b) (k : ℕ) : 0 ≤ wt b k := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  exact div_nonneg (mergerRate_nonneg _ _ _) (by linarith)

/-- Comparison of two expectations: it is enough to compare after every merger. -/
private lemma P_mono {π : SamplePartition n} (hb : 2 ≤ π.parts.card)
    {f g : SamplePartition n → ℝ} (h : ∀ K ⊆ π.parts, 2 ≤ K.card → f (mp π K) ≤ g (mp π K)) :
    P π f ≤ P π g := by
  rw [P_eq hb, P_eq hb]
  refine Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left ?_ (wt_nonneg (by omega) _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hK
  exact h K (mem_powerset.1 h1) h2

/-- The numbers of blocks and of internal blocks, as real numbers. -/
private noncomputable def bc (π : SamplePartition n) : ℝ := π.parts.card

private noncomputable def yc (π : SamplePartition n) : ℝ := (ib π).card

/-- The mean number of merging blocks per block. -/
private noncomputable def qc (π : SamplePartition n) : ℝ :=
  hs (π.parts.card - 1) / (bc π - 1)

private lemma sum_ms_wt {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    ∑ K ∈ ms π, wt π.parts.card K.card = 1 := by
  have := P_eq hb (fun _ => 1)
  rw [P_const] at this
  simpa using this.symm

private lemma P_yc {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π yc = yc π + 1 - yc π * qc π := by
  have h1 := sum_ms_card hb (A := ib π) (Finset.filter_subset _ _)
  have h2 := sum_ms_wt hb
  have h3 : ∀ K ∈ ms π, wt π.parts.card K.card * yc (mp π K) =
      (yc π + 1) * wt π.parts.card K.card - wt π.parts.card K.card * ((ib π ∩ K).card : ℝ) := by
    intro K hK
    obtain ⟨h4, h5⟩ := mem_filter.1 hK
    have h6 : (yc (mp π K) : ℝ) + ((ib π ∩ K).card : ℝ) = yc π + 1 := by
      unfold yc
      exact_mod_cast card_ib_mp (mem_powerset.1 h4) h5
    linear_combination wt π.parts.card K.card * h6
  rw [P_eq hb, sum_congr rfl h3, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_one]
  rfl

private lemma P_bc {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π bc = bc π + 1 - bc π * qc π := by
  have h1 := sum_ms_card hb (A := π.parts) subset_rfl
  have h2 := sum_ms_wt hb
  have h3 : ∀ K ∈ ms π, wt π.parts.card K.card * bc (mp π K) =
      (bc π + 1) * wt π.parts.card K.card - wt π.parts.card K.card * ((π.parts ∩ K).card : ℝ) := by
    intro K hK
    obtain ⟨h4, h5⟩ := mem_filter.1 hK
    have h6 : (bc (mp π K) : ℝ) + ((π.parts ∩ K).card : ℝ) = bc π + 1 := by
      rw [Finset.inter_eq_right.2 (mem_powerset.1 h4)]
      unfold bc
      exact_mod_cast card_mp (mem_powerset.1 h4) h5
    linear_combination wt π.parts.card K.card * h6
  rw [P_eq hb, sum_congr rfl h3, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_one]
  rfl

private lemma P_yc_sq {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (fun ρ => (yc π + 1 - yc ρ) * (yc π - yc ρ)) = yc π * (yc π - 1) / (bc π - 1) := by
  have h1 := sum_ms_card_sq hb (A := ib π) (Finset.filter_subset _ _)
  rw [P_eq hb]
  refine (sum_congr rfl fun K hK => ?_).trans h1
  obtain ⟨h4, h5⟩ := mem_filter.1 hK
  have h6 : (yc (mp π K) : ℝ) + ((ib π ∩ K).card : ℝ) = yc π + 1 := by
    unfold yc
    exact_mod_cast card_ib_mp (mem_powerset.1 h4) h5
  have h7 : ((ib π ∩ K).card : ℝ) = yc π + 1 - yc (mp π K) := by linarith
  rw [h7]
  ring

private lemma P_bc_sq {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (fun ρ => (bc π + 1 - bc ρ) * (bc π - bc ρ)) = bc π := by
  have h1 := sum_ms_card_sq hb (A := π.parts) subset_rfl
  have hb' : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hb
  rw [mul_div_assoc, div_self (by linarith), mul_one] at h1
  rw [P_eq hb]
  refine (sum_congr rfl fun K hK => ?_).trans h1
  obtain ⟨h4, h5⟩ := mem_filter.1 hK
  have h6 : (bc (mp π K) : ℝ) + (K.card : ℝ) = bc π + 1 := by
    unfold bc
    exact_mod_cast card_mp (mem_powerset.1 h4) h5
  have h7 : (K.card : ℝ) = bc π + 1 - bc (mp π K) := by linarith
  rw [Finset.inter_eq_right.2 (mem_powerset.1 h4), h7]
  ring

/-- The law of the number of blocks after one jump. -/
private lemma sum_jp_card {π : SamplePartition n} {c : ℕ} (hc : π.parts.card = c + 1)
    (hc1 : 1 ≤ c) (F : ℕ → ℂ) :
    ∑ ρ, (jp π ρ : ℂ) * F ρ.parts.card = ∑ i ∈ range c,
      ((((c : ℝ) + 1) / (c * ((i + 1) * (i + 2))) : ℝ) : ℂ) * F (c - i) := by
  have hb : 2 ≤ π.parts.card := by omega
  have h1 := sum_jp_mul hb fun ρ => F ρ.parts.card
  have h2 := sum_ms_subset (π := π) (T := ∅) (Finset.empty_subset _) (by simp)
    (fun k => wt π.parts.card k • F (π.parts.card + 1 - k))
  have h3 : ∑ K ∈ ms π, wt π.parts.card K.card • F (mp π K).parts.card =
      ∑ K ∈ (ms π).filter ((∅ : Finset (Finset (Fin n))) ⊆ ·),
        wt π.parts.card K.card • F (π.parts.card + 1 - K.card) := by
    rw [Finset.filter_true_of_mem fun K _ => Finset.empty_subset K]
    refine sum_congr rfl fun K hK => ?_
    obtain ⟨h4, h5⟩ := mem_filter.1 hK
    have := card_mp (mem_powerset.1 h4) h5
    rw [show (mp π K).parts.card = π.parts.card + 1 - K.card by omega]
  simp only [Complex.real_smul] at h1 h2 h3
  rw [h1, h3, h2, hc, sum_Icc_two]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [Finset.card_empty, Nat.sub_zero, Nat.sub_zero, nsmul_eq_mul, ← mul_assoc,
    ← (choose_mul_wt hi').1, show c + 1 + 1 - (i + 2) = c - i by omega]
  push_cast
  ring

/-! ### The jump series on the unit circle -/

private lemma sum_tele (c : ℕ) :
    ∑ i ∈ range c, 1 / (((i : ℝ) + 1) * (i + 2)) = 1 - 1 / ((c : ℝ) + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

private lemma summable_tele : Summable fun i : ℕ => 1 / (((i : ℝ) + 1) * (i + 2)) := by
  refine summable_of_sum_range_le (c := 1) (fun i => by positivity) fun c => ?_
  rw [sum_tele]
  have : (0 : ℝ) ≤ 1 / ((c : ℝ) + 1) := by positivity
  linarith

private lemma tsum_tele_tail (c : ℕ) :
    ∑' i : ℕ, 1 / ((((i + c : ℕ) : ℝ) + 1) * (((i + c : ℕ) : ℝ) + 2)) = 1 / ((c : ℝ) + 1) := by
  have h1 : ∑' i : ℕ, 1 / (((i : ℝ) + 1) * (i + 2)) = 1 := by
    refine HasSum.tsum_eq ((summable_tele.hasSum_iff_tendsto_nat).2 ?_)
    simp only [sum_tele]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 := summable_tele.sum_add_tsum_nat_add c
  rw [sum_tele, h1] at h2
  linarith

private lemma jump_series_inside {z : ℂ} (hz : ‖z‖ < 1) (h0 : z ≠ 0) :
    ∑' i : ℕ, z ^ (i + 1) * ((1 / (((i : ℝ) + 1) * (i + 2)) : ℝ) : ℂ) =
      1 + (z⁻¹ - 1) * Complex.log (1 - z) := by
  have h1 := Complex.hasSum_taylorSeries_neg_log' hz
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  have h3 := h1.sub (h2.mul_left z⁻¹)
  refine HasSum.tsum_eq ?_
  convert! h3 using 1
  · funext i
    have h4 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have h5 : (i : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (i + 1)
    have h6 : (i : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (i + 1)
    push_cast
    field_simp
    ring
  · simp
    field_simp
    ring

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne (hz ▸ Complex.re_le_norm z) fun h => h1 ?_
  have h2 := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, h] at h2
  have h3 : z.im = 0 := by nlinarith
  exact Complex.ext h h3

/-- The generating function of the jumps on the unit circle. -/
private lemma jump_series {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    ∑' i : ℕ, z ^ (i + 1) * ((1 / (((i : ℝ) + 1) * (i + 2)) : ℝ) : ℂ) =
      1 + (z⁻¹ - 1) * Complex.log (1 - z) := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have hcont : ContinuousOn (fun w : ℂ => ∑' i : ℕ, w ^ (i + 1) *
      ((1 / (((i : ℝ) + 1) * (i + 2)) : ℝ) : ℂ)) (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun i => by fun_prop) summable_tele fun i w hw => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) (by simpa using hw))
  have hpath : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[<] 1) (𝓝[Metric.closedBall 0 1] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * z)) :=
        (Continuous.tendsto (by fun_prop) _)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      simp [hz, abs_of_pos hr.1, hr.2.le]
  have hl := (hcont z (by simp [hz])).tendsto.comp hpath
  have hr : Tendsto (fun w : ℂ => 1 + (w⁻¹ - 1) * Complex.log (1 - w)) (𝓝 z)
      (𝓝 (1 + (z⁻¹ - 1) * Complex.log (1 - z))) := by
    have h2 : ContinuousAt (fun w : ℂ => Complex.log (1 - w)) z :=
      ContinuousAt.clog (by fun_prop) (one_sub_mem_slitPlane hz h1)
    exact ((continuousAt_const.add (((continuousAt_inv₀ h0).sub continuousAt_const).mul h2)))
  have hr' := hr.comp (hpath.mono_right nhdsWithin_le_nhds)
  refine tendsto_nhds_unique hl (hr'.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  have h3 : ‖(r : ℂ) * z‖ < 1 := by simp [hz, abs_of_pos hr.1, hr.2]
  exact (jump_series_inside h3 (mul_ne_zero (by exact_mod_cast hr.1.ne') h0)).symm

/-- Truncating the jump series. -/
private lemma jump_series_trunc {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (c : ℕ) :
    ‖∑ i ∈ range c, (z ^ (i + 1) - 1) * ((1 / (((i : ℝ) + 1) * (i + 2)) : ℝ) : ℂ) -
      (z⁻¹ - 1) * Complex.log (1 - z)‖ ≤ 2 / ((c : ℝ) + 1) := by
  set T : ℕ → ℝ := fun i => 1 / (((i : ℝ) + 1) * (i + 2)) with hT
  have hT0 : ∀ i, 0 ≤ T i := fun i => by positivity
  have hb : ∀ i, ‖(z ^ (i + 1) - 1) * (T i : ℂ)‖ ≤ 2 * T i := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hT0 i)]
    refine mul_le_mul_of_nonneg_right ?_ (hT0 i)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, one_pow, norm_one]
    norm_num
  have hs1 : Summable fun i => (z ^ (i + 1) - 1) * (T i : ℂ) :=
    Summable.of_norm_bounded (summable_tele.mul_left 2) hb
  have hs2 : Summable fun i => z ^ (i + 1) * (T i : ℂ) := by
    refine Summable.of_norm_bounded summable_tele fun i => ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (hT0 i)]
  have hs3 : Summable fun i => (T i : ℂ) := Complex.summable_ofReal.2 summable_tele
  have h2 : ∑' i, (z ^ (i + 1) - 1) * (T i : ℂ) = (z⁻¹ - 1) * Complex.log (1 - z) := by
    have h3 : ∑' i, (T i : ℂ) = 1 := by
      have := tsum_tele_tail 0
      rw [← Complex.ofReal_tsum]
      simp only [add_zero, Nat.cast_zero, zero_add, div_one] at this
      rw [hT, this, Complex.ofReal_one]
    simp only [sub_mul, one_mul]
    rw [hs2.tsum_sub hs3, jump_series hz h1, h3]
    ring
  have h4 := hs1.sum_add_tsum_nat_add c
  rw [h2] at h4
  rw [← h4, sub_add_cancel_left, norm_neg]
  refine (tsum_of_norm_bounded ((((summable_nat_add_iff c).2 summable_tele).mul_left 2).hasSum)
    fun i => hb (i + c)).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_tele_tail, mul_one_div]

/-- The local expansion of the jump series at `1`. -/
private lemma jump_series_local {s : ℂ} (hs : s = Complex.I ∨ s = -Complex.I) {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ‖((Complex.exp (-(s * a)))⁻¹ - 1) * Complex.log (1 - Complex.exp (-(s * a))) -
      (s * a) * (Real.log a + s * (Real.pi / 2 : ℝ))‖ ≤ a ^ 2 * (|Real.log a| + 5) := by
  have hsn : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hs0 : s ≠ 0 := fun h => by simp [h] at hsn
  have hsl : Complex.log s = s * (Real.pi / 2 : ℝ) := by
    rcases hs with rfl | rfl
    · rw [Complex.log_I]; push_cast; ring
    · rw [Complex.log_neg_I]; push_cast; ring
  have hsa : |Complex.arg s| = Real.pi / 2 := by
    have hp := Real.pi_pos
    rcases hs with rfl | rfl
    · rw [Complex.arg_I, abs_of_pos (by linarith)]
    · rw [Complex.arg_neg_I, abs_neg, abs_of_pos (by linarith)]
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hva : ‖s * (a : ℂ)‖ = a := by
    rw [norm_mul, hsn, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  set v : ℂ := s * a with hv
  have hv0 : v ≠ 0 := mul_ne_zero hs0 hac
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := v) (by rw [hva]; linarith)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -v) (by rw [norm_neg, hva]; linarith)
  rw [hva] at h1
  rw [norm_neg, hva] at h2
  set ρ₁ : ℂ := Complex.exp v - 1 - v with hρ₁
  set ρ₂ : ℂ := Complex.exp (-v) - 1 - -v with hρ₂
  set δ : ℂ := -ρ₂ / v with hδ
  have hδn : ‖δ‖ ≤ a := by
    rw [hδ, norm_div, norm_neg, hva, div_le_iff₀ ha]
    nlinarith
  have h3 : 1 - Complex.exp (-v) = (a : ℂ) * (s * (1 + δ)) := by
    have : v * δ = -ρ₂ := by rw [hδ]; field_simp
    have h4 : (a : ℂ) * (s * (1 + δ)) = v + v * δ := by rw [hv]; ring
    rw [h4, this, hρ₂]
    ring
  have hδre : 0 < (1 + δ).re := by
    rw [Complex.add_re, Complex.one_re]
    have := (abs_le.1 ((Complex.abs_re_le_norm δ).trans hδn)).1
    linarith
  have h1δ : 1 + δ ≠ 0 := fun h => by rw [h] at hδre; simp at hδre
  have h5 : Complex.log (1 - Complex.exp (-v)) =
      Real.log a + s * (Real.pi / 2 : ℝ) + Complex.log (1 + δ) := by
    rw [h3, Complex.log_ofReal_mul ha (mul_ne_zero hs0 h1δ),
      (Complex.log_mul_eq_add_log_iff hs0 h1δ).2 ?_, hsl]
    · ring
    · have h6 : |Complex.arg (1 + δ)| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hδre)
      have h7 := abs_lt.1 h6
      have h8 := abs_le.1 hsa.le
      constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
  have h6 : ‖Complex.log (1 + δ)‖ ≤ 3 / 2 * a :=
    (Complex.norm_log_one_add_half_le_self (hδn.trans ha2)).trans (by linarith)
  have h7 : (Complex.exp (-v))⁻¹ - 1 = v + ρ₁ := by
    rw [← Complex.exp_neg, neg_neg, hρ₁]
    ring
  set L : ℂ := Real.log a + s * (Real.pi / 2 : ℝ) with hL
  have hLn : ‖L‖ ≤ |Real.log a| + 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, hsn, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    linarith [Real.pi_le_four]
  rw [h7, h5, show (v + ρ₁) * (L + Complex.log (1 + δ)) - v * L =
    v * Complex.log (1 + δ) + ρ₁ * L + ρ₁ * Complex.log (1 + δ) by ring]
  calc _ ≤ a * (3 / 2 * a) + a ^ 2 * (|Real.log a| + 2) + a ^ 2 * (3 / 2 * a) := by
        refine (norm_add₃_le).trans ?_
        rw [norm_mul v, norm_mul ρ₁ L, norm_mul ρ₁, hva]
        gcongr
    _ ≤ a ^ 2 * (|Real.log a| + 5) := by
        nlinarith [sq_nonneg a, abs_nonneg (Real.log a), mul_pos ha ha]

private lemma norm_circle_sub_one_le {s : ℂ} (hs : s = Complex.I ∨ s = -Complex.I) {x : ℝ}
    (hx : 0 ≤ x) : ‖Complex.exp (-(s * x)) - 1‖ ≤ x ∧ ‖Complex.exp (-(s * x)) - 1‖ ≤ 2 := by
  have h1 : ∃ y : ℝ, |y| = x ∧ Complex.exp (-(s * x)) = Complex.exp (Complex.I * y) := by
    rcases hs with rfl | rfl
    · exact ⟨-x, by rw [abs_neg, abs_of_nonneg hx], by push_cast; ring_nf⟩
    · exact ⟨x, abs_of_nonneg hx, by ring_nf⟩
  obtain ⟨y, hy, h2⟩ := h1
  rw [h2]
  refine ⟨?_, ?_⟩
  · have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := y)
    rwa [Real.norm_eq_abs, hy] at this
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_I_mul_ofReal, norm_one]
    norm_num

private lemma sum_circle_le {s : ℂ} (hs : s = Complex.I ∨ s = -Complex.I) {a : ℝ}
    (ha : 0 < a) (c : ℕ) :
    ∑ i ∈ range c, ‖Complex.exp (-(s * a)) ^ (i + 1) - 1‖ / ((i : ℝ) + 2) ≤
      3 * Real.log (1 + a * c) := by
  have h1 : ∀ i : ℕ, ‖Complex.exp (-(s * a)) ^ (i + 1) - 1‖ / ((i : ℝ) + 2) ≤
      3 * (Real.log (1 + a * ((i + 1 : ℕ) : ℝ)) - Real.log (1 + a * (i : ℝ))) := by
    intro i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    set x : ℝ := a * (i + 1) with hx
    have hx0 : 0 < x := by positivity
    have h2 : Complex.exp (-(s * a)) ^ (i + 1) = Complex.exp (-(s * (x : ℝ))) := by
      rw [← Complex.exp_nat_mul, hx]
      push_cast
      ring_nf
    obtain ⟨h3, h4⟩ := norm_circle_sub_one_le hs hx0.le
    rw [h2]
    have h5 : ‖Complex.exp (-(s * (x : ℝ))) - 1‖ ≤ 3 * x / (1 + x) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [norm_nonneg (Complex.exp (-(s * (x : ℝ))) - 1)]
    have h6 : a / (1 + x) ≤ Real.log (1 + a * ((i + 1 : ℕ) : ℝ)) - Real.log (1 + a * (i : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [hx]
      push_cast
      field_simp
      ring
    calc _ ≤ 3 * x / (1 + x) / ((i : ℝ) + 2) := by gcongr
      _ ≤ 3 * (a / (1 + x)) := by
        rw [div_le_iff₀ (by positivity), hx]
        have : 3 * (a * ((i : ℝ) + 1)) / (1 + a * (i + 1)) =
          3 * (a / (1 + a * (i + 1))) * (i + 1) := by ring
        rw [this]
        gcongr
        linarith
      _ ≤ _ := by linarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i : ℕ => Real.log (1 + a * (i : ℝ)))]
  simp

private lemma exp_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp x ∧ |Real.exp x - 1| ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos x
  have h5 : Real.exp x - 1 ≤ x * Real.exp x := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_nonneg (by linarith)]
    exact h5

/-- The truncated exponential sum of the jumps. -/
private noncomputable def jsum (w : ℂ) (c : ℕ) : ℂ :=
  ∑ i ∈ range c, (Complex.exp (w * ((i : ℂ) + 1)) - 1) *
    ((1 / (((i : ℝ) + 1) * (i + 2)) : ℝ) : ℂ)

private lemma sum_inv_eq (c : ℕ) : ∑ i ∈ range c, 1 / ((i : ℝ) + 2) = hs (c + 1) - 1 := by
  rw [hs_eq, Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
  exact sum_congr rfl fun i _ => by ring_nf

private lemma exp_split {s : ℂ} {a g : ℝ} (i : ℕ) :
    Complex.exp (((g : ℂ) - s * a) * ((i : ℂ) + 1)) =
      Complex.exp (-(s * a)) ^ (i + 1) * ((Real.exp (g * (i + 1)) : ℝ) : ℂ) := by
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_circle_pow {s : ℂ} (hs : s = Complex.I ∨ s = -Complex.I) (a : ℝ) (i : ℕ) :
    ‖Complex.exp (-(s * a)) ^ i‖ = 1 := by
  rw [norm_pow, Complex.norm_exp]
  rcases hs with rfl | rfl <;> simp

/-- **Asymptotics of the truncated exponential sum.** -/
private lemma norm_jsum_sub_le {s : ℂ} (hs' : s = Complex.I ∨ s = -Complex.I) {a g : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 1 / 2) (hg : 0 ≤ g) (c : ℕ) :
    ‖jsum (g - s * a) c - ((s * a) * (Real.log a + s * (Real.pi / 2 : ℝ)) +
      ((g * (hs (c + 1) - 1) : ℝ) : ℂ))‖ ≤
      2 / ((c : ℝ) + 1) + a ^ 2 * (|Real.log a| + 5) + 3 * g * Real.log (1 + a * c) +
        g ^ 2 * Real.exp (g * c) * c := by
  set z : ℂ := Complex.exp (-(s * a)) with hz
  have hz1 : ‖z‖ = 1 := by simpa using norm_circle_pow hs' a 1
  have hzne : z ≠ 1 := by
    intro h
    have h2 : ‖s‖ = 1 := by rcases hs' with rfl | rfl <;> simp
    have h3 : ‖-(s * (a : ℂ))‖ = a := by
      rw [norm_neg, norm_mul, h2, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -(s * a)) (by rw [h3]; linarith)
    rw [← hz, h, sub_self, zero_sub, norm_neg, h3] at h1
    nlinarith
  set T : ℕ → ℝ := fun i => 1 / (((i : ℝ) + 1) * (i + 2)) with hT
  have hT0 : ∀ i, 0 ≤ T i := fun i => by positivity
  set A : ℕ → ℂ := fun i => (z ^ (i + 1) - 1) * (T i : ℂ) with hA
  set B : ℕ → ℂ := fun i => ((g * (1 / ((i : ℝ) + 2)) : ℝ) : ℂ) with hB
  set C : ℕ → ℂ := fun i => (z ^ (i + 1) - 1) * ((g * (1 / ((i : ℝ) + 2)) : ℝ) : ℂ) with hC
  set E : ℕ → ℂ := fun i => z ^ (i + 1) *
    (((Real.exp (g * (i + 1)) - 1 - g * (i + 1)) * T i : ℝ) : ℂ) with hE
  have h1 : jsum (g - s * a) c = ∑ i ∈ range c, A i + ∑ i ∈ range c, B i +
      ∑ i ∈ range c, C i + ∑ i ∈ range c, E i := by
    rw [jsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [exp_split, ← hz]
    have h2 : (1 / ((i : ℝ) + 2)) = (i + 1) * T i := by
      simp only [hT]
      field_simp
    have h3 : 1 / (((i : ℝ) + 1) * (i + 2)) = T i := rfl
    simp only [hA, hB, hC, hE, h2, h3]
    push_cast
    ring
  have hBs : ∑ i ∈ range c, B i = ((g * (hs (c + 1) - 1) : ℝ) : ℂ) := by
    rw [hB, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_inv_eq]
  have hAs := jump_series_trunc hz1 hzne c
  have hloc := jump_series_local hs' ha ha2
  rw [← hz] at hloc
  have hCs : ‖∑ i ∈ range c, C i‖ ≤ 3 * g * Real.log (1 + a * c) := by
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ i ∈ range c, ‖C i‖ = g * (‖z ^ (i + 1) - 1‖ / ((i : ℝ) + 2)) := fun i _ => by
      rw [hC]
      simp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    rw [sum_congr rfl h3, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_circle_le hs' ha c) hg
    rw [← hz] at this
    linarith
  have hEs : ‖∑ i ∈ range c, E i‖ ≤ g ^ 2 * Real.exp (g * c) * c := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (g ^ 2 * Real.exp (g * c))
      fun i hi => ?_).trans (by simp [mul_comm]))
    have hi1 : ((i : ℝ) + 1) ≤ c := by exact_mod_cast Finset.mem_range.1 hi
    simp only [hE]
    rw [norm_mul, norm_circle_pow hs', one_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (hT0 i)]
    have h4 := (exp_sub_one_sub_le (x := g * (i + 1)) (by positivity)).1
    calc _ ≤ (g * (i + 1)) ^ 2 * Real.exp (g * (i + 1)) * T i := by gcongr
      _ ≤ (g * (i + 1)) ^ 2 * Real.exp (g * c) * T i := by gcongr
      _ = g ^ 2 * Real.exp (g * c) * (((i : ℝ) + 1) / (i + 2)) := by
        rw [hT]
        field_simp
      _ ≤ g ^ 2 * Real.exp (g * c) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
      _ = _ := mul_one _
  rw [h1, hBs]
  set L : ℂ := (s * a) * (Real.log a + s * (Real.pi / 2 : ℝ)) with hL
  have h5 : ∑ i ∈ range c, A i + ((g * (hs (c + 1) - 1) : ℝ) : ℂ) + ∑ i ∈ range c, C i +
      ∑ i ∈ range c, E i - (L + ((g * (hs (c + 1) - 1) : ℝ) : ℂ)) =
      (∑ i ∈ range c, A i - (z⁻¹ - 1) * Complex.log (1 - z)) +
        ((z⁻¹ - 1) * Complex.log (1 - z) - L) + ∑ i ∈ range c, C i + ∑ i ∈ range c, E i := by ring
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hAs hloc)) hCs)) hEs)

/-- A crude bound for the truncated exponential sum. -/
private lemma norm_jsum_le {s : ℂ} (hs' : s = Complex.I ∨ s = -Complex.I) {a g : ℝ}
    (ha : 0 < a) (hg : 0 ≤ g) (c : ℕ) :
    ‖jsum (g - s * a) c‖ ≤ (a + g) * Real.exp (g * c) * (hs (c + 1) - 1) := by
  rw [← sum_inv_eq, jsum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi1 : ((i : ℝ) + 1) ≤ c := by exact_mod_cast Finset.mem_range.1 hi
  have hT0 : 0 ≤ 1 / (((i : ℝ) + 1) * (i + 2)) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT0, exp_split]
  set z : ℂ := Complex.exp (-(s * a)) with hz
  set R : ℝ := Real.exp (g * (i + 1)) with hR
  have h1 : ‖z ^ (i + 1) - 1‖ ≤ a * (i + 1) := by
    have h2 : z ^ (i + 1) = Complex.exp (-(s * ((a * (i + 1) : ℝ) : ℂ))) := by
      rw [hz, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [h2]
    exact (norm_circle_sub_one_le hs' (by positivity)).1
  have h3 := (exp_sub_one_sub_le (x := g * (i + 1)) (by positivity)).2
  have h4 : z ^ (i + 1) * (R : ℂ) - 1 = (z ^ (i + 1) - 1) * (R : ℂ) + ((R - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  have h5 : R ≤ Real.exp (g * c) := by rw [hR]; gcongr
  have hR0 : 0 < R := Real.exp_pos _
  have h6 : ‖z ^ (i + 1) * (R : ℂ) - 1‖ ≤ (a + g) * (i + 1) * Real.exp (g * c) := by
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR0.le,
      Real.norm_eq_abs]
    calc _ ≤ a * (i + 1) * R + g * (i + 1) * R := by gcongr
      _ = (a + g) * (i + 1) * R := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ (a + g) * (i + 1) * Real.exp (g * c) * (1 / (((i : ℝ) + 1) * (i + 2))) := by gcongr
    _ = _ := by field_simp

/-! ### Branch lengths started from any partition, and the first-step analysis -/

local notation "Steps" n => ℕ → (SamplePartition n → SamplePartition n) × ℝ

/-- The length collected at the rates `r` until one block is left, from the partition `π`. -/
private noncomputable def len (r : SamplePartition n → ℕ) (π : SamplePartition n)
    (ω : Steps n) : ℝ≥0∞ :=
  ∑' k, if 2 ≤ (ctmcJumpChain π ω k).parts.card then
    (r (ctmcJumpChain π ω k) : ℝ≥0∞) * ctmcHoldingTime (rateMatrix volume n) π ω k else 0

private lemma measurable_len_uncurry (r : SamplePartition n → ℕ) (π : SamplePartition n) :
    Measurable (len r π) := by
  refine Measurable.tsum fun k => ?_
  have hY := measurable_ctmcJumpChain (ι := SamplePartition n) π k
  refine Measurable.ite (hY (DiscreteMeasurableSpace.forall_measurableSet
    {ρ : SamplePartition n | 2 ≤ ρ.parts.card})) (Measurable.mul ?_
      (measurable_ctmcHoldingTime π k)) measurable_const
  exact (Measurable.of_discrete (f := fun ρ : SamplePartition n => (r ρ : ℝ≥0∞))).comp hY

private lemma measurable_len (r : SamplePartition n → ℕ) :
    Measurable fun q : SamplePartition n × (Steps n) => len r q.1 q.2 :=
  measurable_from_prod_countable_right fun π => measurable_len_uncurry r π

private lemma measurable_len_step (r : SamplePartition n → ℕ) (π : SamplePartition n) :
    Measurable fun p : ((SamplePartition n → SamplePartition n) × ℝ) × (Steps n) =>
      len r (p.1.1 π) p.2 := by
  have h : Measurable fun p : ((SamplePartition n → SamplePartition n) × ℝ) × (Steps n) =>
      ((p.1.1 π, p.2) : SamplePartition n × (Steps n)) :=
    ((measurable_pi_apply π).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  exact (measurable_len r).comp h

private lemma len_step (r : SamplePartition n → ℕ) (π : SamplePartition n) (ω : Steps n) :
    len r π ω = (if 2 ≤ π.parts.card then
      (r π : ℝ≥0∞) * ctmcHoldingTime (rateMatrix volume n) π ω 0 else 0) +
      len r ((ω 0).1 π) (ctmcShift 1 ω) := by
  unfold len
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  refine tsum_congr fun k => ?_
  have h1 := ctmcJumpChain_shift π ω 1 k
  have h2 := ctmcHoldingTime_shift (Q := rateMatrix volume n) π ω 1 k
  rw [show ctmcJumpChain π ω 1 = (ω 0).1 π from rfl] at h1 h2
  rw [h1, h2, add_comm 1 k]

private lemma hold_eq {π : SamplePartition n} (hb : 2 ≤ π.parts.card) (ω : Steps n) :
    ctmcHoldingTime (rateMatrix volume n) π ω 0 =
      ENNReal.ofReal ((ω 0).2 / ((π.parts.card : ℝ) - 1)) := by
  have h1 := rate_self (π := π) (by omega)
  have hb' : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hb
  have h0 : rateMatrix volume n π π ≠ 0 := fun h => by rw [h] at h1; linarith
  change (if rateMatrix volume n π π = 0 then ∞ else
    ENNReal.ofReal ((ω 0).2 / -rateMatrix volume n π π)) = _
  rw [ite_eq_right h0, h1]

/-- The law of one step of the genealogy. -/
private noncomputable def stepLaw (n : ℕ) :
    Measure ((SamplePartition n → SamplePartition n) × ℝ) :=
  ctmcStepMeasure (isRateMatrix_rateMatrix volume n)

private instance instProbStepLaw (n : ℕ) : IsProbabilityMeasure (stepLaw n) := by
  unfold stepLaw
  infer_instance

private lemma inputMeasure_eq (n : ℕ) :
    inputMeasure volume n = Measure.infinitePi fun _ : ℕ => stepLaw n := by
  unfold inputMeasure stepLaw ctmcInputMeasure
  congr!

private lemma map_first (n : ℕ) :
    (inputMeasure volume n).map (fun ω => (ω 0, ctmcShift 1 ω)) =
      (stepLaw n).prod (inputMeasure volume n) := by
  rw [inputMeasure_eq]
  exact ctmc_map_first_infinitePi _

private lemma measurable_first (n : ℕ) : Measurable
    (fun ω : Steps n => (ω 0, ctmcShift 1 ω)) :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))

private lemma stepLaw_eq (n : ℕ) : stepLaw n =
    (Measure.pi fun π => ((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π).toMeasure).prod
      (expMeasure 1) := rfl

private lemma jumpPMF_toReal (π ρ : SamplePartition n) :
    (((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π) ρ).toReal = jp π ρ :=
  ENNReal.toReal_ofReal (jp_nonneg π ρ)

private instance instProbExp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

/-- Almost surely the next state has positive jump probability. -/
private lemma ae_jp_ne_zero (π : SamplePartition n) :
    ∀ᵐ s ∂stepLaw n, jp π (s.1 π) ≠ 0 := by
  have h1 : ∀ᵐ ρ ∂((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π).toMeasure,
      jp π ρ ≠ 0 := by
    have h2 := (((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π).toMeasure_apply_eq_zero_iff
      (s := {ρ | jp π ρ = 0}) (DiscreteMeasurableSpace.forall_measurableSet _)).2 ?_
    · rw [ae_iff]
      simpa using h2
    · rw [Set.disjoint_left]
      intro ρ hρ h0
      rw [PMF.mem_support_iff] at hρ
      refine hρ ?_
      have := jumpPMF_toReal π ρ
      rw [show jp π ρ = 0 from h0, ENNReal.toReal_eq_zero_iff] at this
      exact this.resolve_right (PMF.apply_ne_top _ _)
  rw [stepLaw_eq]
  have h3 := (measurePreserving_eval (fun π : SamplePartition n =>
    ((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π).toMeasure) π).quasiMeasurePreserving.ae h1
  exact Measure.quasiMeasurePreserving_fst.ae h3

private lemma ae_len_eq_zero (r : SamplePartition n → ℕ) {π : SamplePartition n}
    (hb : π.parts.card = 1) : ∀ᵐ ω ∂inputMeasure volume n, len r π ω = 0 := by
  have h0 : rateMatrix volume n π π = 0 := by
    have := rate_self (π := π) hb.ge
    rw [hb] at this
    simpa using this
  have h1 : ∀ᵐ s ∂stepLaw n, s.1 π = π := by
    filter_upwards [ae_jp_ne_zero π] with s hs
    by_contra h
    exact hs (by simp [jp, ctmcJumpMatrix, h0, Ne.symm h])
  have h2 : ∀ᵐ ω ∂inputMeasure volume n, ∀ k, (ω k).1 π = π := by
    rw [ae_all_iff, inputMeasure_eq]
    intro k
    have h3 := measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw n) k
    exact h3.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with ω hω
  have h3 : ∀ k, ctmcJumpChain π ω k = π := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (ω k).1 (ctmcJumpChain π ω k) = π
      rw [ih, hω]
  unfold len
  simp [h3, hb]

private lemma lintegral_exp : ∫⁻ x, ENNReal.ofReal x ∂expMeasure 1 = 1 := by
  have h1 : Integrable (fun x : ℝ => x) (expMeasure 1) := integrable_id_expMeasure one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_nonneg_gammaMeasure 1 1),
    integral_id_expMeasure one_pos]
  simp

/-- For any collection rate `r` with `r π ≤ π.parts.card`, the expected branch length from a
partition with `b` blocks is at most `2 * b`. -/
private lemma lintegral_len_le (hn : 0 < n) {r : SamplePartition n → ℕ}
    (hr : ∀ π, r π ≤ π.parts.card) : ∀ (b : ℕ) (π : SamplePartition n), π.parts.card = b →
      ∫⁻ ω, len r π ω ∂inputMeasure volume n ≤ 2 * b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro π hπ
  rcases (one_le_card_parts hn π).eq_or_lt with h1 | h2
  · rw [lintegral_congr_ae (ae_len_eq_zero r h1.symm)]
    simp
  · have hb : 2 ≤ π.parts.card := h2
    have hb' : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hb
    have hm : Measurable fun p : ((SamplePartition n → SamplePartition n) × ℝ) × (Steps n) =>
        len r (p.1.1 π) p.2 := by
      exact measurable_len_step r π
    have e1 : ∀ ω : Steps n, len r π ω = (r π : ℝ≥0∞) *
        ENNReal.ofReal ((ω 0).2 / ((π.parts.card : ℝ) - 1)) +
          len r ((ω 0).1 π) (ctmcShift 1 ω) := fun ω => by
      rw [len_step, ite_eq_left hb, hold_eq hb]
    have e2 : ∫⁻ ω, len r π ω ∂inputMeasure volume n =
        ∫⁻ p, ((r π : ℝ≥0∞) * ENNReal.ofReal (p.1.2 / ((π.parts.card : ℝ) - 1)) +
          len r (p.1.1 π) p.2) ∂(stepLaw n).prod (inputMeasure volume n) := by
      rw [← map_first, lintegral_map (by fun_prop) (measurable_first n)]
      exact lintegral_congr e1
    rw [e2, lintegral_add_right _ hm, lintegral_prod _ hm.aemeasurable]
    have e3 : ∫⁻ p, (r π : ℝ≥0∞) * ENNReal.ofReal (p.1.2 / ((π.parts.card : ℝ) - 1))
        ∂(stepLaw n).prod (inputMeasure volume n) ≤ 2 := by
      rw [lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [lintegral_const_mul _ (by fun_prop), stepLaw_eq, lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const, measure_univ, mul_one]
      have e4 : ∀ x : ℝ, ENNReal.ofReal (x / ((π.parts.card : ℝ) - 1)) =
          ENNReal.ofReal (((π.parts.card : ℝ) - 1)⁻¹) * ENNReal.ofReal x := fun x => by
        rw [← ENNReal.ofReal_mul (by rw [inv_nonneg]; linarith), div_eq_inv_mul]
      simp only [e4]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_exp, mul_one,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have : (r π : ℝ) ≤ π.parts.card := by exact_mod_cast hr π
      rw [ENNReal.toReal_ofNat, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    have e5 : ∫⁻ s, ∫⁻ ω, len r (s.1 π) ω ∂inputMeasure volume n ∂stepLaw n ≤
        2 * ((b - 1 : ℕ) : ℝ≥0∞) := by
      calc _ ≤ ∫⁻ _, 2 * ((b - 1 : ℕ) : ℝ≥0∞) ∂stepLaw n := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_jp_ne_zero π] with s hs
            have h3 : (s.1 π).parts.card < b := by
              by_contra h
              exact hs (jp_eq_zero hb (by omega))
            refine (ih _ h3 _ rfl).trans ?_
            gcongr
            omega
        _ = _ := by simp
    calc _ ≤ 2 + 2 * ((b - 1 : ℕ) : ℝ≥0∞) := add_le_add e3 e5
      _ = 2 * (b : ℝ≥0∞) := by
        have : b = (b - 1) + 1 := by omega
        conv_rhs => rw [this]
        push_cast
        ring

private lemma ae_len_lt_top (hn : 0 < n) {r : SamplePartition n → ℕ}
    (hr : ∀ π, r π ≤ π.parts.card) (π : SamplePartition n) :
    ∀ᵐ ω ∂inputMeasure volume n, len r π ω < ∞ :=
  ae_lt_top (measurable_len_uncurry r π)
    (ne_top_of_le_ne_top (by finiteness) (lintegral_len_le hn hr _ π rfl))

private lemma integral_cexp_exp {w : ℂ} (hw : w.re ≤ 0) :
    ∫ x, Complex.exp (w * ((max x 0 : ℝ) : ℂ)) ∂expMeasure 1 = 1 / (1 - w) := by
  have h1 : ∀ x : ℝ, (gammaPDF 1 1 x).toReal • Complex.exp (w * ((max x 0 : ℝ) : ℂ)) =
      Set.indicator (Set.Ici 0) (fun x : ℝ => Complex.exp ((w - 1) * x)) x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, Set.indicator_of_mem (Set.mem_Ici.2 hx),
        ENNReal.toReal_ofReal (by positivity), max_eq_left hx]
      simp only [Real.rpow_zero, mul_one, Real.Gamma_one, div_one, Real.rpow_one, sub_self, one_mul]
      rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [gammaPDF_of_neg (not_le.1 hx), Set.indicator_of_notMem (by simpa using hx)]
      simp
  have hre : (w - 1).re < 0 := by simp; linarith
  rw [expMeasure, integral_gammaMeasure_eq_integral_smul]
  simp only [h1]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi hre]
  have h2 : w - 1 ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have h3 : 1 - w ≠ 0 := fun h => h2 (by linear_combination -h)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- The exponential functional of the length collected at the rates `r`. -/
private noncomputable def expFun (z : ℂ) (r : SamplePartition n → ℕ) (π : SamplePartition n) : ℂ :=
  ∫ ω, Complex.exp (z * ((len r π ω).toReal : ℂ)) ∂inputMeasure volume n

private lemma expFun_one (hn : 0 < n) (z : ℂ) (r : SamplePartition n → ℕ) {π : SamplePartition n}
    (hb : π.parts.card ≤ 1) : expFun z r π = 1 := by
  have hb1 : π.parts.card = 1 := le_antisymm hb (one_le_card_parts hn π)
  unfold expFun
  rw [integral_congr_ae (g := fun _ => (1 : ℂ))]
  · simp
  · filter_upwards [ae_len_eq_zero r hb1] with ω hω
    simp [hω]

private lemma norm_cexp_le {z : ℂ} (hz : z.re ≤ 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (z * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hz hx

/-- **First-step analysis** of the exponential functional. -/
private lemma expFun_step (hn : 0 < n) {z : ℂ} (hz : z.re ≤ 0) {r : SamplePartition n → ℕ}
    (hr : ∀ π, r π ≤ π.parts.card) {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    (1 - z * ((r π / ((π.parts.card : ℝ) - 1) : ℝ) : ℂ)) * expFun z r π =
      ∑ ρ, (jp π ρ : ℂ) * expFun z r ρ := by
  have hb' : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hb
  have hc : (0 : ℝ) < (π.parts.card : ℝ) - 1 := by linarith
  set c : ℝ := r π / ((π.parts.card : ℝ) - 1) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hwre : (z * (c : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hz hc0
  let H : ((SamplePartition n → SamplePartition n) × ℝ) × (Steps n) → ℂ := fun p =>
    Complex.exp ((z * (c : ℂ)) * ((max p.1.2 0 : ℝ) : ℂ)) *
      Complex.exp (z * ((len r (p.1.1 π) p.2).toReal : ℂ))
  have hm : Measurable fun p : ((SamplePartition n → SamplePartition n) × ℝ) × (Steps n) =>
      len r (p.1.1 π) p.2 :=
    measurable_len_step r π
  have hHm : Measurable H := by
    have := hm.ennreal_toReal
    fun_prop
  have hHb : ∀ p, ‖H p‖ ≤ 1 := fun p => by
    rw [norm_mul]
    exact (mul_le_mul (norm_cexp_le hwre (le_max_right _ _))
      (norm_cexp_le hz ENNReal.toReal_nonneg) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hHi : Integrable H ((stepLaw n).prod (inputMeasure volume n)) :=
    Integrable.of_bound hHm.aestronglyMeasurable 1 (ae_of_all _ hHb)
  have e1 : expFun z r π = ∫ ω, H (ω 0, ctmcShift 1 ω) ∂inputMeasure volume n := by
    refine integral_congr_ae ?_
    filter_upwards [ae_len_lt_top hn hr π] with ω hω
    have h1 := len_step r π ω
    rw [ite_eq_left hb, hold_eq hb] at h1
    rw [h1] at hω
    obtain ⟨h2, h3⟩ := ENNReal.add_lt_top.1 hω
    rw [h1, ENNReal.toReal_add h2.ne h3.ne, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    simp only [H]
    rw [← Complex.exp_add]
    congr 1
    have h4 : (ENNReal.ofReal ((ω 0).2 / ((π.parts.card : ℝ) - 1))).toReal =
        max (ω 0).2 0 / ((π.parts.card : ℝ) - 1) := by
      rw [ENNReal.toReal_ofReal', ← max_div_div_right hc.le, zero_div]
    rw [h4, hcdef]
    push_cast
    ring
  have e2 : expFun z r π = ∫ s, Complex.exp ((z * (c : ℂ)) * ((max s.2 0 : ℝ) : ℂ)) *
      expFun z r (s.1 π) ∂stepLaw n := by
    rw [e1, ← integral_map (φ := fun ω : Steps n => (ω 0, ctmcShift 1 ω)) (f := H)
      (measurable_first n).aemeasurable hHm.aestronglyMeasurable, map_first, integral_prod _ hHi]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [H]
    rw [integral_const_mul]
    rfl
  have e3 : expFun z r π = (∑ ρ, (jp π ρ : ℂ) * expFun z r ρ) * (1 / (1 - z * (c : ℂ))) := by
    rw [e2, stepLaw_eq, ← integral_cexp_exp hwre]
    have h5 := integral_prod_mul (μ := Measure.pi fun π : SamplePartition n =>
      ((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π).toMeasure) (ν := expMeasure 1)
      (fun ξ => expFun z r (ξ π)) (fun x => Complex.exp ((z * (c : ℂ)) * ((max x 0 : ℝ) : ℂ)))
    have h6 : ∫ ξ : SamplePartition n → SamplePartition n, expFun z r (ξ π)
        ∂(Measure.pi fun π : SamplePartition n =>
          ((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π).toMeasure) =
        ∑ ρ, (jp π ρ : ℂ) * expFun z r ρ := by
      rw [integral_comp_eval (μ := fun π : SamplePartition n =>
        ((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π).toMeasure) (i := π)
        (f := expFun z r) (Measurable.of_discrete).aestronglyMeasurable, PMF.integral_eq_sum]
      refine sum_congr rfl fun ρ _ => ?_
      rw [jumpPMF_toReal, Complex.real_smul]
    rw [← h6, ← h5]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only
    ring
  have h7 : 1 - z * (c : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [e3]
  field_simp

/-- Maximum principle for the first-step linear system: if `G` bounds `‖1 - B‖` at one block
and its expected decrease at each merger dominates the defect of `B`, then `‖E - B‖ ≤ G`. -/
private lemma norm_expFun_sub_le (hn : 0 < n) {z : ℂ} (hz : z.re ≤ 0) {r : SamplePartition n → ℕ}
    (hr : ∀ π, r π ≤ π.parts.card) {B : SamplePartition n → ℂ} {G : SamplePartition n → ℝ}
    (h1 : ∀ π, π.parts.card ≤ 1 → ‖1 - B π‖ ≤ G π)
    (h2 : ∀ π, 2 ≤ π.parts.card → ‖∑ ρ, (jp π ρ : ℂ) * B ρ -
      (1 - z * ((r π / ((π.parts.card : ℝ) - 1) : ℝ) : ℂ)) * B π‖ ≤ G π - ∑ ρ, jp π ρ * G ρ) :
    ∀ (b : ℕ) (π : SamplePartition n), π.parts.card = b → ‖expFun z r π - B π‖ ≤ G π := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro π hπ
  rcases Nat.lt_or_ge π.parts.card 2 with hb | hb
  · rw [expFun_one hn z r (by omega)]
    exact h1 π (by omega)
  have hb' : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hb
  have hc : (0 : ℝ) < (π.parts.card : ℝ) - 1 := by linarith
  set c : ℝ := r π / ((π.parts.card : ℝ) - 1) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hs := expFun_step hn hz hr hb
  rw [← hcdef] at hs
  have hnorm : 1 ≤ ‖1 - z * (c : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have := mul_nonpos_of_nonpos_of_nonneg hz hc0
    linarith
  have e1 : (1 - z * (c : ℂ)) * (expFun z r π - B π) =
      ∑ ρ, (jp π ρ : ℂ) * (expFun z r ρ - B ρ) + (∑ ρ, (jp π ρ : ℂ) * B ρ -
        (1 - z * (c : ℂ)) * B π) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hs]
    ring
  have e2 : ‖∑ ρ, (jp π ρ : ℂ) * (expFun z r ρ - B ρ)‖ ≤ ∑ ρ, jp π ρ * G ρ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jp_nonneg π ρ)]
    by_cases h : ρ.parts.card < π.parts.card
    · exact mul_le_mul_of_nonneg_left (ih _ (hπ ▸ h) ρ rfl) (jp_nonneg π ρ)
    · rw [jp_eq_zero hb (not_lt.1 h), zero_mul, zero_mul]
  calc ‖expFun z r π - B π‖ ≤ ‖1 - z * (c : ℂ)‖ * ‖expFun z r π - B π‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hnorm
    _ = ‖(1 - z * (c : ℂ)) * (expFun z r π - B π)‖ := (norm_mul _ _).symm
    _ ≤ ∑ ρ, jp π ρ * G ρ + (G π - ∑ ρ, jp π ρ * G ρ) := by
        rw [e1]
        exact (norm_add_le _ _).trans (add_le_add e2 (h2 π hb))
    _ = G π := by ring

/-! ### Potentials with a controlled expected decrease -/

private lemma hs_ge_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ hs m := by
  rw [hs_eq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : ℕ => 1 / ((i : ℝ) + 1))
    (fun i _ => by positivity) (Finset.mem_range.2 hm))
  simp

private lemma hs_le_self (m : ℕ) : hs m ≤ m := by
  rw [hs_eq]
  refine (Finset.sum_le_card_nsmul (range m) _ 1 fun i _ => ?_).trans (by simp)
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Elementary facts on the state `π` and its mean number of merging blocks. -/
private lemma state_facts {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    2 ≤ bc π ∧ 0 ≤ yc π ∧ yc π ≤ bc π ∧ 1 ≤ hs (π.parts.card - 1) ∧
      (bc π - 1) * qc π = hs (π.parts.card - 1) ∧ 1 / (bc π - 1) ≤ qc π ∧ qc π ≤ 1 := by
  have h1 : (2 : ℝ) ≤ bc π := by unfold bc; exact_mod_cast hb
  have h2 := hs_ge_one (m := π.parts.card - 1) (by omega)
  have h3 := hs_le_self (π.parts.card - 1)
  have h4 : ((π.parts.card - 1 : ℕ) : ℝ) = bc π - 1 := by
    rw [Nat.cast_sub (by omega), bc, Nat.cast_one]
  rw [h4] at h3
  refine ⟨h1, Nat.cast_nonneg _, ?_, h2, ?_, ?_, ?_⟩
  · unfold yc bc ib
    exact_mod_cast Finset.card_filter_le _ _
  · unfold qc
    field_simp [show bc π - 1 ≠ 0 by linarith]
  · unfold qc
    gcongr
    linarith
  · unfold qc
    rw [div_le_one (by linarith)]
    exact h3

private lemma bc_mp_le {π : SamplePartition n} {K : Finset (Finset (Fin n))}
    (hK : K ⊆ π.parts) (h2 : 2 ≤ K.card) : bc (mp π K) ≤ bc π - 1 := by
  have h1 := card_mp hK h2
  have h3 : (mp π K).parts.card + 1 ≤ π.parts.card := by omega
  unfold bc
  have : ((mp π K).parts.card : ℝ) + 1 ≤ π.parts.card := by exact_mod_cast h3
  linarith

/-- Lyapunov potential for mergers starting with at most `N` blocks: under the hypotheses of
`P_pot` (`DriftHyp`, `4 ≤ l`), it decreases in expectation by at least `1` for `2 ≤ b ≤ N` and
does not increase above `N`. -/
private noncomputable def pot (m l N : ℝ) (π : SamplePartition n) : ℝ :=
  min (bc π) m + 4 / l * min (bc π) N

/-- Drift hypothesis: for every `b ≥ 2` with `m ≤ b`, the harmonic number `H_(b - 1)` is at
least `l / 2` (bounding the expected merger size from below). -/
private def DriftHyp (m l : ℝ) : Prop := ∀ b : ℕ, 2 ≤ b → m ≤ b → l / 2 ≤ hs (b - 1)

private lemma bq_ge {m l : ℝ} (hd : DriftHyp m l) {π : SamplePartition n}
    (hb : 2 ≤ π.parts.card) (hm : m ≤ bc π) :
    l / 2 ≤ bc π * qc π ∧ l / 2 ≤ (bc π - 1) * qc π := by
  obtain ⟨h1, -, -, h2, h3, h4, -⟩ := state_facts hb
  have h5 := hd _ hb hm
  have h6 : 0 ≤ qc π := le_trans (by have : 0 < bc π - 1 := by linarith
                                     positivity) h4
  rw [h3]
  refine ⟨?_, h5⟩
  nlinarith

private lemma P_pot {m l N : ℝ} (hd : DriftHyp m l) (hl : 4 ≤ l)
    {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (pot m l N) ≤ pot m l N π ∧ (bc π ≤ N → P π (pot m l N) ≤ pot m l N π - 1) := by
  have hl4 : 0 < 4 / l := by positivity
  have hstep : ∀ K ⊆ π.parts, 2 ≤ K.card → pot m l N (mp π K) ≤ pot m l N π := fun K hK h2 => by
    have := bc_mp_le hK h2
    unfold pot
    have h3 : min (bc (mp π K)) m ≤ min (bc π) m := min_le_min_right _ (by linarith)
    have h4 : min (bc (mp π K)) N ≤ min (bc π) N := min_le_min_right _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h4 hl4.le]
  refine ⟨?_, fun hN => ?_⟩
  · have := P_mono hb (f := pot m l N) (g := fun _ => pot m l N π) hstep
    rwa [P_const] at this
  · rcases le_or_gt (bc π) m with hm | hm
    · have := P_mono hb (f := pot m l N) (g := fun _ => pot m l N π - 1) fun K hK h2 => by
        have := bc_mp_le hK h2
        unfold pot
        have h4 : min (bc (mp π K)) N ≤ min (bc π) N := min_le_min_right _ (by linarith)
        rw [min_eq_left hm, min_eq_left (show bc (mp π K) ≤ m by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left h4 hl4.le]
      rwa [P_const] at this
    · have h5 := P_mono hb (f := pot m l N) (g := fun ρ => m + 4 / l * bc ρ) fun K _ _ => by
        unfold pot
        gcongr
        · exact min_le_right _ _
        · exact min_le_left _ _
      rw [P_add, P_mul, P_const, P_bc hb] at h5
      refine h5.trans ?_
      unfold pot
      rw [min_eq_right hm.le, min_eq_left hN]
      have h6 := (bq_ge hd hb hm.le).1
      have h7 : 4 / l * (l / 2 - 1) ≥ 1 := by
        have : 4 / l * (l / 2 - 1) = 2 - 4 / l := by field_simp; ring
        rw [this]
        have : 4 / l ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h6 hl4.le]

private lemma pot_nonneg {m l N : ℝ} (hm : 0 ≤ m) (hl : 4 ≤ l) (hN : 0 ≤ N)
    (π : SamplePartition n) : 0 ≤ pot m l N π := by
  have : 0 ≤ bc π := Nat.cast_nonneg _
  unfold pot
  positivity

/-- Lyapunov potential bounding the reciprocal-block sum over mergers with `M ≤ b`: under the
hypotheses of `P_lpot` (`DriftHyp`, `4 ≤ l`, `0 < M`, `m ≤ M`), it decreases in expectation by at
least `1 / (2 b)` when `M ≤ b`. -/
private noncomputable def lpot (l M : ℝ) (π : SamplePartition n) : ℝ :=
  4 / l * Real.log (1 + bc π / M)

private lemma P_lpot {m l M : ℝ} (hd : DriftHyp m l) (hl : 4 ≤ l) (hM : 0 < M) (hmM : m ≤ M)
    {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (lpot l M) ≤ lpot l M π ∧ (M ≤ bc π → P π (lpot l M) ≤ lpot l M π - 1 / (2 * bc π)) := by
  have hl4 : 0 < 4 / l := by positivity
  have hbπ : 2 ≤ bc π := (state_facts hb).1
  have h0 : ∀ ρ : SamplePartition n, 0 ≤ bc ρ := fun ρ => Nat.cast_nonneg _
  refine ⟨?_, fun hN => ?_⟩
  · have := P_mono hb (f := lpot l M) (g := fun _ => lpot l M π) fun K hK h2 => by
      have := bc_mp_le hK h2
      have := h0 (mp π K)
      unfold lpot
      gcongr
      linarith
    rwa [P_const] at this
  · have h5 := P_mono hb (f := lpot l M)
      (g := fun ρ => (lpot l M π - 4 / l * (bc π / (M + bc π))) + 4 / l / (M + bc π) * bc ρ)
      fun K hK h2 => by
        have h1 := h0 (mp π K)
        unfold lpot
        have h6 : Real.log (1 + bc (mp π K) / M) - Real.log (1 + bc π / M) ≤
            (bc (mp π K) - bc π) / (M + bc π) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
          field_simp
          ring
        have h7 := mul_le_mul_of_nonneg_left h6 hl4.le
        have h8 : 4 / l * ((bc (mp π K) - bc π) / (M + bc π)) =
          4 / l / (M + bc π) * bc (mp π K) - 4 / l * (bc π / (M + bc π)) := by ring
        linarith
    rw [P_add, P_mul, P_const, P_bc hb] at h5
    refine h5.trans ?_
    have h6 := (bq_ge hd hb (hmM.trans hN)).1
    have h9 : 1 / (2 * bc π) ≤ 4 / l / (M + bc π) * (bc π * qc π - 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : 1 ≤ 4 / l * (bc π * qc π - 1) := by
        have : 1 ≤ 4 / l * (l / 4) := by field_simp; exact le_rfl
        refine this.trans ?_
        gcongr
        linarith
      nlinarith
    have h11 : 4 / l / (M + bc π) * (bc π + 1 - bc π * qc π) =
      4 / l * (bc π / (M + bc π)) - 4 / l / (M + bc π) * (bc π * qc π - 1) := by ring
    rw [h11]
    linarith

/-! ### The potentials for the internal blocks -/

/-- The potential of the fraction of internal blocks. -/
private noncomputable def phi1 (m l : ℝ) (π : SamplePartition n) : ℝ :=
  4 / l * (yc π + pot m l n π)

/-- The potential of the number of internal blocks. -/
private noncomputable def phi2 (m l : ℝ) (π : SamplePartition n) : ℝ :=
  4 / l * (bc π * yc π + n * pot m l n π)

/-- The potential of the squared number of internal blocks per block. -/
private noncomputable def phi3 (m l : ℝ) (π : SamplePartition n) : ℝ :=
  4 / l * ((yc π ^ 2 + phi2 m l π) + (2 * m + 1) * pot m l n π)

private lemma bc_le (π : SamplePartition n) : bc π ≤ n := by
  unfold bc
  have := π.card_parts_le_card
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private lemma P_phi1 {m l : ℝ} (hd : DriftHyp m l) (hl : 4 ≤ l)
    {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (phi1 m l) ≤ phi1 m l π - 4 / l * (yc π * qc π) := by
  have hl4 : 0 < 4 / l := by positivity
  have h1 := (P_pot (N := n) hd hl hb).2 (bc_le π)
  unfold phi1
  rw [P_mul, P_add]
  have h2 := P_yc hb
  rw [show P π (fun ρ => yc ρ) = P π yc from rfl, h2]
  have h3 : yc π + 1 - yc π * qc π + P π (fun ρ => pot m l n ρ) ≤
      yc π + pot m l n π - yc π * qc π := by linarith
  have := mul_le_mul_of_nonneg_left h3 hl4.le
  linarith

private lemma P_phi2 {m l : ℝ} (hd : DriftHyp m l) (hl : 4 ≤ l)
    {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (phi2 m l) ≤ phi2 m l π - 4 / l * (bc π * qc π * yc π) := by
  have hl4 : 0 < 4 / l := by positivity
  have h1 := (P_pot (N := n) hd hl hb).2 (bc_le π)
  have h2 : P π (fun ρ => bc ρ * yc ρ) ≤ P π (fun ρ => bc π * yc ρ) := P_mono hb fun K hK h2 => by
    have := bc_mp_le hK h2
    have h3 : 0 ≤ yc (mp π K) := Nat.cast_nonneg _
    nlinarith
  rw [P_mul, P_yc hb] at h2
  unfold phi2
  rw [P_mul, P_add, P_mul]
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
  have h5 := bc_le π
  have h3 : P π (fun ρ => bc ρ * yc ρ) + n * P π (fun ρ => pot m l n ρ) ≤
      bc π * yc π + n * pot m l n π - bc π * qc π * yc π := by nlinarith
  have := mul_le_mul_of_nonneg_left h3 hl4.le
  linarith

/-- The second moment of the change of the number of internal blocks. -/
private lemma P_yc_diff {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (fun ρ => (yc π - yc ρ) ^ 2) = yc π * (yc π - 1) / (bc π - 1) - yc π * qc π + 1 := by
  have h1 := P_yc_sq hb
  have h2 := P_yc hb
  have h3 : P π (fun ρ => (yc π - yc ρ) ^ 2) =
      P π (fun ρ => (yc π + 1 - yc ρ) * (yc π - yc ρ) + yc ρ) + P π (fun _ => - yc π) := by
    rw [← P_add]
    congr 1
    funext ρ
    ring
  rw [h3, P_add, P_const, h1, show P π (fun ρ => yc ρ) = P π yc from rfl, h2]
  ring

private lemma P_bc_diff {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (fun ρ => (bc π - bc ρ) ^ 2) = bc π - bc π * qc π + 1 := by
  have h1 := P_bc_sq hb
  have h2 := P_bc hb
  have h3 : P π (fun ρ => (bc π - bc ρ) ^ 2) =
      P π (fun ρ => (bc π + 1 - bc ρ) * (bc π - bc ρ) + bc ρ) + P π (fun _ => - bc π) := by
    rw [← P_add]
    congr 1
    funext ρ
    ring
  rw [h3, P_add, P_const, h1, show P π (fun ρ => bc ρ) = P π bc from rfl, h2]
  ring

private lemma P_yc_pow {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (fun ρ => yc ρ ^ 2) ≤ yc π ^ 2 - yc π ^ 2 * qc π + 2 * yc π + 1 := by
  have h1 := P_yc_diff hb
  have h2 := P_yc hb
  obtain ⟨h4, h5, h6, h7, h8, h9, h10⟩ := state_facts hb
  have h3 : P π (fun ρ => yc ρ ^ 2) =
      P π (fun ρ => (yc π - yc ρ) ^ 2 + (2 * yc π) * yc ρ) + P π (fun _ => - yc π ^ 2) := by
    rw [← P_add]
    congr 1
    funext ρ
    ring
  rw [h3, P_add, P_const, P_mul, h1, show P π (fun ρ => yc ρ) = P π yc from rfl, h2]
  have h11 : yc π * (yc π - 1) / (bc π - 1) ≤ yc π ^ 2 * qc π := by
    have h12 : yc π * (yc π - 1) / (bc π - 1) = (yc π ^ 2 - yc π) * (1 / (bc π - 1)) := by ring
    rw [h12]
    have h13 : 0 < 1 / (bc π - 1) := by
      have : 0 < bc π - 1 := by linarith
      positivity
    nlinarith [sq_nonneg (yc π)]
  have h14 : 0 ≤ yc π * qc π := by
    have : 0 < 1 / (bc π - 1) := by
      have : 0 < bc π - 1 := by linarith
      positivity
    exact mul_nonneg h5 (this.le.trans h9)
  nlinarith

private lemma P_phi3 {m l : ℝ} (hd : DriftHyp m l) (hl : 4 ≤ l) (hm : 0 ≤ m)
    {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    P π (phi3 m l) ≤ phi3 m l π - 4 / l * (yc π ^ 2 * qc π) := by
  have hl4 : 0 < 4 / l := by positivity
  have h1 := (P_pot (N := n) hd hl hb).2 (bc_le π)
  have h2 := P_yc_pow hb
  have h3 := P_phi2 hd hl hb
  obtain ⟨h4, h5, h6, h7, h8, h9, h10⟩ := state_facts hb
  have hq : 0 ≤ qc π := le_trans (by have : 0 < bc π - 1 := by linarith
                                     positivity) h9
  unfold phi3
  rw [P_mul, P_add, P_add, P_mul]
  have h11 : 2 * yc π ≤ 4 / l * (bc π * qc π * yc π) + 2 * m := by
    rcases le_or_gt m (bc π) with h | h
    · have h12 := (bq_ge hd hb h).1
      have h13 : 2 ≤ 4 / l * (bc π * qc π) := by
        have : (2 : ℝ) = 4 / l * (l / 2) := by field_simp; norm_num
        rw [this]
        gcongr
      nlinarith
    · have : 0 ≤ 4 / l * (bc π * qc π * yc π) := by
        have : 0 ≤ bc π := by linarith
        positivity
      linarith
  have h15 : (2 * m + 1) * P π (fun ρ => pot m l n ρ) ≤ (2 * m + 1) * (pot m l n π - 1) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h16 : P π (fun ρ => yc ρ ^ 2) + P π (fun ρ => phi2 m l ρ) +
      (2 * m + 1) * P π (fun ρ => pot m l n ρ) ≤
      yc π ^ 2 + phi2 m l π + (2 * m + 1) * pot m l n π - yc π ^ 2 * qc π := by
    have : P π (fun ρ => phi2 m l ρ) ≤ phi2 m l π - 4 / l * (bc π * qc π * yc π) := h3
    linarith
  have := mul_le_mul_of_nonneg_left h16 hl4.le
  linarith

/-! ### Comparison of the two exponential functionals with explicit exponentials -/

private lemma bot_card (n : ℕ) : (⊥ : SamplePartition n).parts.card = n := by
  rw [Finpartition.card_bot]
  simp

/-- **The total length**: the exponential functional is close to an explicit exponential. -/
private lemma norm_expFun_total_sub_le (hn : 0 < n) {m l M C₁ C₂ : ℝ} (hd : DriftHyp m l)
    (hl : 4 ≤ l) (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M) {w z : ℂ}
    (hw : 0 ≤ w.re) (hz : z.re ≤ 0) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∀ c : ℕ, 1 ≤ c → c + 1 ≤ n → ‖jsum w c + z‖ ≤ C₁)
    (h2 : ∀ c : ℕ, 1 ≤ c → c + 1 ≤ n → M ≤ (c : ℝ) + 1 →
      ‖jsum w c + z‖ ≤ 2 / ((c : ℝ) + 1) + C₂) :
    ‖expFun z (fun π : SamplePartition n => π.parts.card) ⊥ - Complex.exp (-(w * n))‖ ≤
      ‖1 - Complex.exp (-w)‖ + 2 * C₁ * (m + 4 / l * M) + 2 * C₂ * (m + 4 / l * n) +
        8 * (4 / l * Real.log (1 + n / M)) := by
  have hl4 : 0 < 4 / l := by positivity
  set B : SamplePartition n → ℂ := fun π => Complex.exp (-(w * (π.parts.card : ℂ))) with hB
  set G : SamplePartition n → ℝ := fun π => ((‖1 - Complex.exp (-w)‖ +
    2 * C₁ * pot m l M π) + 2 * C₂ * pot m l n π) + 8 * lpot l M π with hG
  have hlp : ∀ π : SamplePartition n, 0 ≤ lpot l M π := fun π => by
    have h0 : 0 ≤ bc π := Nat.cast_nonneg _
    have : 0 ≤ Real.log (1 + bc π / M) := Real.log_nonneg (by
      have : 0 ≤ bc π / M := by positivity
      linarith)
    unfold lpot
    positivity
  have hp1 : ∀ π : SamplePartition n, 0 ≤ pot m l M π := fun π => pot_nonneg hm hl hM.le π
  have hp2 : ∀ π : SamplePartition n, 0 ≤ pot m l n π := fun π =>
    pot_nonneg hm hl (Nat.cast_nonneg _) π
  have key := norm_expFun_sub_le hn hz (r := fun π : SamplePartition n => π.parts.card)
    (fun _ => le_rfl) (B := B) (G := G) ?_ ?_ _ ⊥ rfl
  · have e1 : B ⊥ = Complex.exp (-(w * n)) := by simp only [hB, bot_card n]
    rw [e1] at key
    refine key.trans ?_
    have e2 : bc (⊥ : SamplePartition n) = n := by unfold bc; rw [bot_card n]
    have e3 : pot m l M (⊥ : SamplePartition n) ≤ m + 4 / l * M := by
      unfold pot
      gcongr
      · exact min_le_right _ _
      · exact min_le_right _ _
    have e4 : pot m l n (⊥ : SamplePartition n) ≤ m + 4 / l * n := by
      unfold pot
      gcongr
      · exact min_le_right _ _
      · exact min_le_right _ _
    have e5 : lpot l M (⊥ : SamplePartition n) = 4 / l * Real.log (1 + n / M) := by
      unfold lpot
      rw [e2]
    simp only [hG]
    rw [e5]
    gcongr
  · intro π hπ
    have hπ1 : π.parts.card = 1 := le_antisymm hπ (one_le_card_parts hn π)
    simp only [hB, hG, hπ1, Nat.cast_one, mul_one]
    have := hlp π
    have := mul_nonneg hC₁ (hp1 π)
    have := mul_nonneg hC₂ (hp2 π)
    linarith
  · intro π hb
    obtain ⟨c, hc⟩ : ∃ c, π.parts.card = c + 1 := ⟨π.parts.card - 1, by omega⟩
    have hc1 : 1 ≤ c := by omega
    have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    have hcc : (c : ℂ) ≠ 0 := by
      have : c ≠ 0 := by omega
      exact_mod_cast this
    have hbc : bc π = (c : ℝ) + 1 := by unfold bc; rw [hc]; push_cast; rfl
    have hcn : c + 1 ≤ n := by
      have := bc_le π
      rw [hbc] at this
      exact_mod_cast this
    -- the defect
    have e1 : ∑ ρ, (jp π ρ : ℂ) * B ρ - (1 - z * (((π.parts.card : ℕ) /
        ((π.parts.card : ℝ) - 1) : ℝ) : ℂ)) * B π =
        B π * (((((c : ℝ) + 1) / c : ℝ) : ℂ) * (jsum w c + z)) := by
      have h3 := sum_jp_card hc hc1 (fun k => Complex.exp (-(w * (k : ℂ))))
      have h4 : ∀ i ∈ range c, ((((c : ℝ) + 1) / (c * ((i + 1) * (i + 2))) : ℝ) : ℂ) *
          Complex.exp (-(w * ((c - i : ℕ) : ℂ))) = B π * (((((c : ℝ) + 1) / c : ℝ) : ℂ) *
            ((Complex.exp (w * ((i : ℂ) + 1)) - 1) *
              ((1 / (((i : ℝ) + 1) * (i + 2)) : ℝ) : ℂ) +
                ((1 / (((i : ℝ) + 1) * (i + 2)) : ℝ) : ℂ))) := fun i hi => by
        have h5 : Complex.exp (-(w * ((c - i : ℕ) : ℂ))) =
            B π * Complex.exp (w * ((i : ℂ) + 1)) := by
          simp only [hB]
          rw [← Complex.exp_add, hc, Nat.cast_sub (Finset.mem_range.1 hi).le]
          congr 1
          push_cast
          ring
        rw [h5]
        push_cast
        field_simp
        ring
      rw [h3, sum_congr rfl h4, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Complex.ofReal_sum, sum_tele, ← jsum, hc]
      have h6 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
    have hBn : ‖B π‖ ≤ 1 := by
      have := norm_cexp_le (z := -w) (by simpa using hw) (Nat.cast_nonneg (α := ℝ) π.parts.card)
      simpa [hB, neg_mul] using this
    have hratio : ((c : ℝ) + 1) / c ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have e2 : ‖B π * (((((c : ℝ) + 1) / c : ℝ) : ℂ) * (jsum w c + z))‖ ≤
        2 * ‖jsum w c + z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 * (2 * ‖jsum w c + z‖) := by gcongr
        _ = _ := one_mul _
    rw [e1]
    refine e2.trans ?_
    have e3 : ∑ ρ, jp π ρ * G ρ = ((‖1 - Complex.exp (-w)‖ +
        2 * C₁ * P π (pot m l M)) + 2 * C₂ * P π (pot m l n)) + 8 * P π (lpot l M) := by
      change P π G = _
      rw [hG, P_add, P_add, P_add, P_mul, P_mul, P_mul, P_const]
    rw [e3]
    simp only [hG]
    obtain ⟨p1, p2⟩ := P_pot (N := M) hd hl hb
    obtain ⟨q1, q2⟩ := P_pot (N := n) hd hl hb
    obtain ⟨r1, r2⟩ := P_lpot hd hl hM hmM hb
    have q3 := q2 (bc_le π)
    have t1 := mul_le_mul_of_nonneg_left p1 hC₁
    have t2 := mul_le_mul_of_nonneg_left q3 hC₂
    rcases le_or_gt M (bc π) with h | h
    · have r3 := r2 h
      have h7 := h2 c hc1 hcn (hbc ▸ h)
      rw [hbc] at r3
      have h8 : 8 * (1 / (2 * ((c : ℝ) + 1))) = 2 * (2 / ((c : ℝ) + 1)) := by
        field_simp
        norm_num
      linarith
    · have p3 := mul_le_mul_of_nonneg_left (p2 h.le) hC₁
      have h7 := h1 c hc1 hcn
      linarith

private lemma exp_neg_taylor {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-b) - Real.exp (-a) + (b - a) * Real.exp (-a)| ≤ (b - a) ^ 2 := by
  have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have ha1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha0 := Real.exp_pos (-a)
  have h2 : Real.exp (-b) - Real.exp (-a) + (b - a) * Real.exp (-a) =
      Real.exp (-a) * (Real.exp (a - b) - 1 - (a - b)) := by rw [h1]; ring
  rw [h2, abs_mul, abs_of_pos ha0]
  rcases le_or_gt b a with h | h
  · have h3 := (exp_sub_one_sub_le (x := a - b) (by linarith)).1
    have h4 : Real.exp (-a) * Real.exp (a - b) ≤ 1 := by
      rw [← h1]
      exact Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ Real.exp (-a) * ((a - b) ^ 2 * Real.exp (a - b)) := by gcongr
      _ = (a - b) ^ 2 * (Real.exp (-a) * Real.exp (a - b)) := by ring
      _ ≤ (a - b) ^ 2 * 1 := by gcongr
      _ = _ := by ring
  · have h3 := Real.add_one_le_exp (a - b)
    have h5 := Real.add_one_le_exp (b - a)
    have h6 : Real.exp (b - a) * Real.exp (a - b) = 1 := by rw [← Real.exp_add]; simp
    have h7 := Real.exp_pos (a - b)
    have h8 : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h9 : |Real.exp (a - b) - 1 - (a - b)| ≤ (b - a) ^ 2 := by
      rw [abs_of_nonneg (by linarith)]
      have h10 : (1 + (b - a)) * Real.exp (a - b) ≤ 1 := by nlinarith
      nlinarith
    calc _ ≤ 1 * (b - a) ^ 2 := by gcongr
      _ = _ := one_mul _

/-- The error of the internal length. -/
private noncomputable def errI (m l M D x N : ℝ) : ℝ :=
  x * (2 + D / l * (4 / l * (m + 4 / l * N)) + 2 * D / l ^ 2 * (m + 4 / l * N) +
    6 * (m + 4 / l * M)) +
  x ^ 2 * (2 / l ^ 2 * (4 / l * (4 / l * (N * (m + 4 / l * N)) +
    (2 * m + 1) * (m + 4 / l * N)) + 2 * m * (m + 4 / l * N)) +
    (2 / l ^ 2 + 2 * N / l ^ 4) * (m + 4 / l * N))

/-- Linear trial functional `qI` in the number of internal blocks and total blocks used in the
Laplace-transform approximation for internal branch length. -/
private noncomputable def qI (l : ℝ) (π : SamplePartition n) : ℝ := yc π / l + bc π / l ^ 2

private lemma qI_nonneg {l : ℝ} (hl : 4 ≤ l) (π : SamplePartition n) : 0 ≤ qI l π := by
  have h1 : 0 ≤ yc π := Nat.cast_nonneg _
  have h2 : 0 ≤ bc π := Nat.cast_nonneg _
  unfold qI
  positivity

/-- For `l ≠ 0` and `2 ≤ b`, equals the additive one-jump residual `P(qI) - qI + y / (b - 1)` of
`qI` (expected one-jump change of `qI` plus expected internal length accrued before the jump). -/
private noncomputable def dI (l : ℝ) (π : SamplePartition n) : ℝ :=
  yc π / (bc π - 1) * ((l - hs (π.parts.card - 1)) / l) + (l - bc π * qc π + 1) / l ^ 2

private lemma internal_second {l x : ℝ} (hl : 4 ≤ l) {π : SamplePartition n}
    (hb : 2 ≤ π.parts.card) :
    P π (fun ρ => (x * qI l ρ - x * qI l π) ^ 2) ≤ x ^ 2 * (2 / l ^ 2 * (yc π ^ 2 / (bc π - 1)) +
      (2 / l ^ 2 + 2 * n / l ^ 4)) := by
  have hl0 : 0 < l := by linarith
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := state_facts hb
  have hbn : π.parts.card ≤ n := by
    have h := bc_le π
    unfold bc at h
    exact_mod_cast h
  have hc1 : 0 < bc π - 1 := by linarith
  set b := bc π with hbdef
  set y := yc π with hydef
  set k := qc π with hkdef
  set h := hs (π.parts.card - 1) with hhdef
  have hk0 : 0 ≤ k := le_trans (by positivity) s6
  have h1 : P π (fun ρ => (x * qI l ρ - x * qI l π) ^ 2) ≤ P π (fun ρ =>
      x ^ 2 * (2 / l ^ 2) * (yc π - yc ρ) ^ 2 + x ^ 2 * (2 / l ^ 4) * (bc π - bc ρ) ^ 2) := by
    refine P_mono hb fun K _ _ => ?_
    set u := yc π - yc (mp π K)
    set v := bc π - bc (mp π K)
    have h2 : (x * qI l (mp π K) - x * qI l π) ^ 2 = x ^ 2 * (u / l + v / l ^ 2) ^ 2 := by
      simp only [qI, u, v]
      ring
    rw [h2]
    have h3 : (u / l + v / l ^ 2) ^ 2 ≤ 2 * (u / l) ^ 2 + 2 * (v / l ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (u / l - v / l ^ 2)]
    calc _ ≤ x ^ 2 * (2 * (u / l) ^ 2 + 2 * (v / l ^ 2) ^ 2) := by gcongr
      _ = _ := by field_simp
  refine h1.trans ?_
  rw [P_add, P_mul, P_mul, P_yc_diff hb, P_bc_diff hb]
  have h4 : yc π * (yc π - 1) / (bc π - 1) - yc π * qc π + 1 ≤ y ^ 2 / (b - 1) + 1 := by
    have h5 : yc π * (yc π - 1) / (bc π - 1) ≤ y ^ 2 / (b - 1) := by
      gcongr
      nlinarith
    have h6 : 0 ≤ yc π * qc π := mul_nonneg s2 hk0
    linarith
  have h7 : bc π - bc π * qc π + 1 ≤ n := by
    have h8 := bc_le π
    have h9 : 1 ≤ bc π * qc π := by
      have : 1 ≤ b * k := by nlinarith
      exact this
    linarith
  calc _ ≤ x ^ 2 * (2 / l ^ 2) * (y ^ 2 / (b - 1) + 1) + x ^ 2 * (2 / l ^ 4) * n := by
        gcongr
    _ = _ := by ring

/-- The defect of the approximate Laplace transform. -/
private lemma internal_defect {l x : ℝ} (hl : 4 ≤ l) (hx : 0 ≤ x) {π : SamplePartition n}
    (hb : 2 ≤ π.parts.card) :
    |P π (fun ρ => Real.exp (-(x * qI l ρ))) -
      (1 + x * (yc π / (bc π - 1))) * Real.exp (-(x * qI l π))| ≤ x * |dI l π| +
        x ^ 2 * (2 / l ^ 2 * (yc π ^ 2 / (bc π - 1)) + (2 / l ^ 2 + 2 * n / l ^ 4)) := by
  have hl0 : 0 < l := by linarith
  have hq0 := fun π : SamplePartition n => qI_nonneg hl π
  refine le_trans ?_ (add_le_add le_rfl (internal_second (x := x) hl hb))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := state_facts hb
  have hbn : π.parts.card ≤ n := by
    have h := bc_le π
    unfold bc at h
    exact_mod_cast h
  have hc1 : 0 < bc π - 1 := by linarith
  set b := bc π with hbdef
  set y := yc π with hydef
  set k := qc π with hkdef
  set h := hs (π.parts.card - 1) with hhdef
  have hk0 : 0 ≤ k := le_trans (by positivity) s6
  set B : SamplePartition n → ℝ := fun π => Real.exp (-(x * qI l π)) with hB
  -- the second-order expansion
  have hB1 : B π ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hx (hq0 π)
    linarith)
  have hB0 : 0 < B π := Real.exp_pos _
  have hT : ∀ ρ, |B ρ - B π + (x * qI l ρ - x * qI l π) * B π| ≤
      (x * qI l ρ - x * qI l π) ^ 2 := fun ρ =>
    exp_neg_taylor (mul_nonneg hx (hq0 π)) (mul_nonneg hx (hq0 ρ))
  have e2 : |P π (fun ρ => B ρ + ((x * B π) * qI l ρ + (- B π - x * qI l π * B π)))| ≤
      P π (fun ρ => (x * qI l ρ - x * qI l π) ^ 2) := by
    unfold P
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
    rw [abs_mul, abs_of_nonneg (jp_nonneg π ρ)]
    refine mul_le_mul_of_nonneg_left ?_ (jp_nonneg π ρ)
    convert hT ρ using 2
    ring
  rw [P_add, P_add, P_mul, P_const] at e2
  have e3 : P π (fun ρ => qI l ρ) = (y + 1 - y * k) / l + (b + 1 - b * k) / l ^ 2 := by
    have : (fun ρ => qI l ρ) = fun ρ : SamplePartition n => 1 / l * yc ρ + 1 / l ^ 2 * bc ρ := by
      funext ρ
      simp only [qI]
      ring
    rw [this, P_add, P_mul, P_mul, show P π (fun ρ => yc ρ) = P π yc from rfl,
      show P π (fun ρ => bc ρ) = P π bc from rfl, P_yc hb, P_bc hb]
    ring
  -- the drift
  set d : ℝ := dI l π with hd0
  have hddef : d = y / (b - 1) * ((l - h) / l) + (l - b * k + 1) / l ^ 2 := rfl
  have hbk : b * k = h + k := by rw [← s5]; ring
  have e5 : |P π B - (1 + x * (y / (b - 1))) * B π| ≤ x * |d| +
      P π (fun ρ => (x * qI l ρ - x * qI l π) ^ 2) := by
    have h1 : P π B - (1 + x * (y / (b - 1))) * B π =
        (P π (fun ρ => B ρ) + (x * B π * P π (fun ρ => qI l ρ) + (-B π - x * qI l π * B π))) -
          x * B π * d := by
      rw [e3]
      have h2 : y * k = y / (b - 1) * h := by
        rw [← s5]
        field_simp
      have h3 : qI l π = y / l + b / l ^ 2 := rfl
      rw [h3, h2, hddef]
      change P π B - _ = P π B + _ - _
      field_simp
      ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ e2
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc x * B π * |d| ≤ x * 1 * |d| := by gcongr
      _ = _ := by ring
  exact e5

/-- Bound on the additive one-jump residual `dI = P(qI) - qI + y / (b - 1)`. -/
private lemma internal_drift {m l M D : ℝ} (hd : DriftHyp m l) (hl : 4 ≤ l)
    (hmM : m ≤ M) (hD : 1 ≤ D)
    (hu : ∀ b : ℕ, 2 ≤ b → b ≤ n → hs (b - 1) ≤ l + 1)
    (hD2 : ∀ b : ℕ, 2 ≤ b → b ≤ n → M ≤ b → |l - hs (b - 1)| ≤ D) {π : SamplePartition n}
    (hb : 2 ≤ π.parts.card) :
    |dI l π| ≤ D / l * (phi1 m l π - P π (phi1 m l)) +
      2 * D / l ^ 2 * (pot m l n π - P π (pot m l n)) +
        6 * (pot m l M π - P π (pot m l M)) := by
  have hl0 : 0 < l := by linarith
  have hl4 : 0 < 4 / l := by positivity
  have p0 := P_phi1 hd hl hb
  obtain ⟨p1, p2⟩ := P_pot (N := M) hd hl hb
  have p3 := (P_pot (N := n) hd hl hb).2 (bc_le π)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := state_facts hb
  have hbn : π.parts.card ≤ n := by
    have h := bc_le π
    unfold bc at h
    exact_mod_cast h
  have hc1 : 0 < bc π - 1 := by linarith
  set b := bc π with hbdef
  set y := yc π with hydef
  set k := qc π with hkdef
  set h := hs (π.parts.card - 1) with hhdef
  have hk0 : 0 ≤ k := le_trans (by positivity) s6
  set d : ℝ := dI l π with hd0
  have hddef : d = y / (b - 1) * ((l - h) / l) + (l - b * k + 1) / l ^ 2 := rfl
  have hbk : b * k = h + k := by rw [← s5]; ring
  have hy1 : 0 ≤ y / (b - 1) := by positivity
  have h1 : 0 ≤ 4 / l * (y * k) := by positivity
  have h2 : D / l * (4 / l * (y * k)) ≤ D / l * (phi1 m l π - P π (phi1 m l)) := by
    gcongr
    linarith
  have h3 : 2 * D / l ^ 2 * 1 ≤ 2 * D / l ^ 2 * (pot m l n π - P π (pot m l n)) := by
    gcongr
    linarith
  have hk1 : |l - b * k + 1| ≤ |l - h| + 1 := by
    rw [hbk, show l - (h + k) + 1 = (l - h) + (1 - k) by ring]
    refine (abs_add_le _ _).trans ?_
    gcongr
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h4 : |d| ≤ y / (b - 1) * (|l - h| / l) + (|l - h| + 1) / l ^ 2 := by
    rw [hddef]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hy1, abs_div, abs_of_pos hl0, abs_div,
      abs_of_pos (show 0 < l ^ 2 by positivity)]
    gcongr
  rcases le_or_gt M b with hMb | hMb
  · have h5 := hD2 _ hb hbn hMb
    have h6 := (bq_ge hd hb (hmM.trans hMb)).2
    have h7 : y / (b - 1) ≤ 4 / l * (y * k) := by
      rw [div_le_iff₀ hc1]
      have : 1 ≤ 4 / l * ((b - 1) * k) := by
        calc (1 : ℝ) ≤ 4 / l * (l / 2) := by field_simp; norm_num
          _ ≤ _ := by gcongr
      calc y = y * 1 := (mul_one y).symm
        _ ≤ y * (4 / l * ((b - 1) * k)) := by gcongr
        _ = _ := by ring
    have h8 : y / (b - 1) * (|l - h| / l) ≤ D / l * (4 / l * (y * k)) := by
      rw [mul_comm]
      gcongr
    have h9 : (|l - h| + 1) / l ^ 2 ≤ 2 * D / l ^ 2 * 1 := by
      rw [mul_one]
      gcongr
      linarith
    have h10 : 0 ≤ 6 * (pot m l M π - P π (pot m l M)) := by linarith
    linarith
  · have h5 := p2 hMb.le
    have h6 : |l - h| ≤ l := by
      have := hu _ hb hbn
      rw [abs_le]
      constructor <;> linarith
    have h7 : y / (b - 1) ≤ 2 := by
      rw [div_le_iff₀ hc1]
      linarith
    have h8 : y / (b - 1) * (|l - h| / l) ≤ 2 * 1 := by
      gcongr
      rw [div_le_one hl0]
      exact h6
    have h9 : (|l - h| + 1) / l ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have h10 : 0 ≤ D / l * (4 / l * (y * k)) := by positivity
    have h11 : 0 ≤ 2 * D / l ^ 2 * 1 := by positivity
    linarith

private lemma internal_square {m l : ℝ} (hd : DriftHyp m l) (hl : 4 ≤ l) (hm : 0 ≤ m)
    {π : SamplePartition n} (hb : 2 ≤ π.parts.card) :
    yc π ^ 2 / (bc π - 1) ≤ (phi3 m l π - P π (phi3 m l)) +
      2 * m * (pot m l n π - P π (pot m l n)) := by
  have hl0 : 0 < l := by linarith
  have hl4 : 0 < 4 / l := by positivity
  have p3 := (P_pot (N := n) hd hl hb).2 (bc_le π)
  have p4 := P_phi3 hd hl hm hb
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := state_facts hb
  have hbn : π.parts.card ≤ n := by
    have h := bc_le π
    unfold bc at h
    exact_mod_cast h
  have hc1 : 0 < bc π - 1 := by linarith
  set b := bc π with hbdef
  set y := yc π with hydef
  set k := qc π with hkdef
  set h := hs (π.parts.card - 1) with hhdef
  have hk0 : 0 ≤ k := le_trans (by positivity) s6
  have h1 : 0 ≤ 4 / l * (y ^ 2 * k) := by positivity
  have h2 : 2 * m * 1 ≤ 2 * m * (pot m l n π - P π (pot m l n)) := by
    gcongr
    linarith
  rcases le_or_gt m b with hmb | hmb
  · have h6 := (bq_ge hd hb hmb).2
    have h7 : y ^ 2 / (b - 1) ≤ 4 / l * (y ^ 2 * k) := by
      rw [div_le_iff₀ hc1]
      have : 1 ≤ 4 / l * ((b - 1) * k) := by
        calc (1 : ℝ) ≤ 4 / l * (l / 2) := by field_simp; norm_num
          _ ≤ _ := by gcongr
      calc y ^ 2 = y ^ 2 * 1 := (mul_one _).symm
        _ ≤ y ^ 2 * (4 / l * ((b - 1) * k)) := by gcongr
        _ = _ := by ring
    linarith
  · have h7 : y ^ 2 / (b - 1) ≤ 2 * m := by
      rw [div_le_iff₀ hc1]
      nlinarith
    linarith

/-- **The internal length**: its Laplace transform is close to an explicit exponential. -/
private lemma norm_expFun_internal_sub_le (hn : 0 < n) {m l M D x : ℝ} (hd : DriftHyp m l)
    (hl : 4 ≤ l) (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M) (hx : 0 ≤ x)
    (hD : 1 ≤ D) (hu : ∀ b : ℕ, 2 ≤ b → b ≤ n → hs (b - 1) ≤ l + 1)
    (hD2 : ∀ b : ℕ, 2 ≤ b → b ≤ n → M ≤ b → |l - hs (b - 1)| ≤ D) :
    ‖expFun ((-x : ℝ) : ℂ) (fun π : SamplePartition n => (ib π).card) ⊥ -
      ((Real.exp (-(x * (n / l ^ 2))) : ℝ) : ℂ)‖ ≤ errI m l M D x n := by
  have hl0 : 0 < l := by linarith
  have hl4 : 0 < 4 / l := by positivity
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hy0 : ∀ π : SamplePartition n, 0 ≤ yc π := fun π => Nat.cast_nonneg _
  have hb0 : ∀ π : SamplePartition n, 0 ≤ bc π := fun π => Nat.cast_nonneg _
  have hq0 := fun π : SamplePartition n => qI_nonneg hl π
  have hp1 : ∀ π : SamplePartition n, 0 ≤ pot m l M π := fun π => pot_nonneg hm hl hM.le π
  have hp2 : ∀ π : SamplePartition n, 0 ≤ pot m l n π := fun π => pot_nonneg hm hl hN π
  have hf1 : ∀ π : SamplePartition n, 0 ≤ phi1 m l π := fun π => by
    have := hy0 π
    have := hp2 π
    unfold phi1
    positivity
  have hf3 : ∀ π : SamplePartition n, 0 ≤ phi3 m l π := fun π => by
    have := hy0 π
    have := hp2 π
    have := hb0 π
    unfold phi3 phi2
    positivity
  set G : SamplePartition n → ℝ := fun π =>
    x * (((2 + D / l * phi1 m l π) + 2 * D / l ^ 2 * pot m l n π) + 6 * pot m l M π) +
    x ^ 2 * (2 / l ^ 2 * (phi3 m l π + 2 * m * pot m l n π) +
      (2 / l ^ 2 + 2 * n / l ^ 4) * pot m l n π) with hG
  have key := norm_expFun_sub_le hn (z := ((-x : ℝ) : ℂ)) (by simpa using hx)
    (r := fun π : SamplePartition n => (ib π).card)
    (fun π => Finset.card_filter_le _ _) (B := fun π => ((Real.exp (-(x * qI l π)) : ℝ) : ℂ))
    (G := G) ?_ ?_ _ ⊥ rfl
  · have e2 : bc (⊥ : SamplePartition n) = n := by unfold bc; rw [bot_card n]
    have e1 : yc (⊥ : SamplePartition n) = 0 := by
      have : ib (⊥ : SamplePartition n) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun B hB => ?_
        obtain ⟨i, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB
        simp
      unfold yc
      rw [this]
      simp
    have e3 : pot m l M (⊥ : SamplePartition n) ≤ m + 4 / l * M := by
      unfold pot
      gcongr
      · exact min_le_right _ _
      · exact min_le_right _ _
    have e4 : pot m l n (⊥ : SamplePartition n) ≤ m + 4 / l * n := by
      unfold pot
      gcongr
      · exact min_le_right _ _
      · exact min_le_right _ _
    have e5 : qI l (⊥ : SamplePartition n) = n / l ^ 2 := by simp only [qI, e1, e2]; ring
    rw [e5] at key
    refine key.trans ?_
    have e6 : phi1 m l (⊥ : SamplePartition n) ≤ 4 / l * (m + 4 / l * n) := by
      unfold phi1
      rw [e1, zero_add]
      gcongr
    have e7 : phi3 m l (⊥ : SamplePartition n) ≤ 4 / l * (4 / l * (n * (m + 4 / l * n)) +
        (2 * m + 1) * (m + 4 / l * n)) := by
      unfold phi3 phi2
      rw [e1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      gcongr
    simp only [hG, errI]
    gcongr
  · intro π hπ
    have hπ1 : π.parts.card = 1 := le_antisymm hπ (one_le_card_parts hn π)
    have h1 : bc π = 1 := by unfold bc; rw [hπ1]; simp
    have h2 : yc π ≤ 1 := by
      rw [← h1]
      unfold yc bc ib
      exact_mod_cast Finset.card_filter_le _ _
    have h3 : qI l π ≤ 2 := by
      simp only [qI]
      rw [h1]
      have : yc π / l ≤ 1 := by rw [div_le_one hl0]; linarith
      have : 1 / l ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have h4 := Real.add_one_le_exp (-(x * qI l π))
    have h5 : Real.exp (-(x * qI l π)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hx (hq0 π)
      linarith)
    have h6 : ‖(1 : ℂ) - ((Real.exp (-(x * qI l π)) : ℝ) : ℂ)‖ = 1 - Real.exp (-(x * qI l π)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [h6]
    have h7 : x * qI l π ≤ x * 2 := by gcongr
    have h8 : 0 ≤ x * (D / l * phi1 m l π + 2 * D / l ^ 2 * pot m l n π + 6 * pot m l M π) := by
      have := hf1 π
      have := hp1 π
      have := hp2 π
      positivity
    have h9 : 0 ≤ x ^ 2 * (2 / l ^ 2 * (phi3 m l π + 2 * m * pot m l n π) +
      (2 / l ^ 2 + 2 * n / l ^ 4) * pot m l n π) := by
      have := hf3 π
      have := hp2 π
      positivity
    simp only [hG]
    linarith
  · intro π hb
    have e1 : ∑ ρ, (jp π ρ : ℂ) * ((Real.exp (-(x * qI l ρ)) : ℝ) : ℂ) -
        (1 - ((-x : ℝ) : ℂ) * ((((ib π).card : ℝ) / ((π.parts.card : ℝ) - 1) : ℝ) : ℂ)) *
          ((Real.exp (-(x * qI l π)) : ℝ) : ℂ) =
        ((P π (fun ρ => Real.exp (-(x * qI l ρ))) -
          (1 + x * (yc π / (bc π - 1))) * Real.exp (-(x * qI l π)) : ℝ) : ℂ) := by
      simp only [P, yc, bc]
      push_cast
      ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs]
    have p3 := (P_pot (N := n) hd hl hb).2 (bc_le π)
    have e7 := internal_drift hd hl hmM hD hu hD2 hb
    have e8 := internal_square hd hl hm hb
    have e6 : ∑ ρ, jp π ρ * G ρ =
        x * (((2 + D / l * P π (phi1 m l)) + 2 * D / l ^ 2 * P π (pot m l n)) +
          6 * P π (pot m l M)) + x ^ 2 * (2 / l ^ 2 * (P π (phi3 m l) + 2 * m * P π (pot m l n)) +
            (2 / l ^ 2 + 2 * n / l ^ 4) * P π (pot m l n)) := by
      change P π G = _
      rw [hG, P_add, P_mul, P_mul, P_add, P_add, P_add, P_add, P_mul, P_mul, P_mul, P_mul, P_mul,
        P_add, P_mul, P_const]
    have e9 : 2 / l ^ 2 * (yc π ^ 2 / (bc π - 1)) + (2 / l ^ 2 + 2 * n / l ^ 4) ≤
        2 / l ^ 2 * ((phi3 m l π - P π (phi3 m l)) +
          2 * m * (pot m l n π - P π (pot m l n))) +
        (2 / l ^ 2 + 2 * n / l ^ 4) * (pot m l n π - P π (pot m l n)) := by
      have h1 : (2 / l ^ 2 + 2 * n / l ^ 4) * 1 ≤
          (2 / l ^ 2 + 2 * n / l ^ 4) * (pot m l n π - P π (pot m l n)) := by
        gcongr
        linarith
      have h2 := mul_le_mul_of_nonneg_left e8 (show 0 ≤ 2 / l ^ 2 by positivity)
      linarith
    rw [e6]
    refine (internal_defect hl hx hb).trans ((add_le_add (mul_le_mul_of_nonneg_left e7 hx)
      (mul_le_mul_of_nonneg_left e9 (sq_nonneg x))).trans (le_of_eq ?_))
    simp only [hG]
    ring

/-! ### Asymptotics -/

private lemma tendsto_log_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero

private lemma tendsto_log_sq_div : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
  simpa using (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero

private lemma tendsto_const_div (c : ℝ) : Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

private lemma tendsto_pow_mul_exp_half (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-(x / 2))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.atTop_div_const (zero_lt_two' ℝ))
  have h2 := h1.const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply, id]
  rw [← mul_assoc, ← mul_pow]
  congr 2
  ring

/-- The centering `x + log x + κ`. -/
private noncomputable def lam (κ x : ℝ) : ℝ := x + Real.log x + κ

private lemma tendsto_kap (κ : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x + κ) / x) atTop (𝓝 0) := by
  have := tendsto_log_div.add (tendsto_const_div κ)
  rw [add_zero] at this
  exact this.congr fun x => by ring

private lemma tendsto_lam_div (κ : ℝ) : Tendsto (fun x : ℝ => lam κ x / x) atTop (𝓝 1) := by
  have := (tendsto_kap κ).const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold lam
  field_simp
  ring

private lemma tendsto_log_lam (κ : ℝ) :
    Tendsto (fun x : ℝ => Real.log (lam κ x / x)) atTop (𝓝 0) := by
  have := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_lam_div κ)
  simpa [Function.comp_def] using this

private lemma log_lam_eq (κ : ℝ) : ∀ᶠ x : ℝ in atTop, 0 < lam κ x ∧
    Real.log (lam κ x) = Real.log x + Real.log (lam κ x / x) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_lam_div κ).eventually (lt_mem_nhds zero_lt_one)]
    with x hx h
  have h1 : 0 < lam κ x := by
    have := mul_pos h hx
    rwa [div_mul_cancel₀ _ hx.ne'] at this
  refine ⟨h1, ?_⟩
  rw [Real.log_div h1.ne' hx.ne']
  ring

/-- The rescaled error of the truncated exponential sum. -/
private noncomputable def eps (τ x : ℝ) : ℝ :=
  τ * |lam (Real.log τ) x * (Real.log τ + Real.log (lam (Real.log τ) x) - x) + x ^ 2| +
  Real.pi * τ / 2 * (2 * Real.log x + 2 + |Real.log x + Real.log τ|) +
  τ ^ 2 * lam (Real.log τ) x ^ 2 * Real.exp (-x) *
    (|Real.log τ + Real.log (lam (Real.log τ) x) - x| + 5) +
  3 * (Real.pi * τ / 2) * Real.log (1 + τ * lam (Real.log τ) x) +
  (Real.pi * τ / 2) ^ 2 * Real.exp (Real.pi * τ / 2)

private lemma tendsto_eps {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun x : ℝ => eps τ x / x) atTop (𝓝 0) := by
  set κ := Real.log τ with hκ
  have hk := tendsto_kap κ
  have hu := tendsto_lam_div κ
  have hlu := tendsto_log_lam κ
  have hlu' : Tendsto (fun x : ℝ => Real.log (lam κ x / x) / x) atTop (𝓝 0) :=
    hlu.div_atTop tendsto_id
  have hks : Tendsto (fun x : ℝ => (Real.log x + κ) ^ 2 / x) atTop (𝓝 0) := by
    have := (tendsto_log_sq_div.add (tendsto_log_div.const_mul (2 * κ))).add
      (tendsto_const_div (κ ^ 2))
    simp only [mul_zero, add_zero] at this
    exact this.congr fun x => by ring
  have h1 : Tendsto (fun x : ℝ => |Real.log (lam κ x / x) + (Real.log x + κ) ^ 2 / x +
      (Real.log x + κ) / x * Real.log (lam κ x / x)|) atTop (𝓝 0) := by
    simpa using ((hlu.add hks).add (hk.mul hlu)).abs
  have h2 : Tendsto (fun x : ℝ => 2 * (Real.log x / x) + 2 / x + |(Real.log x + κ) / x|)
      atTop (𝓝 0) := by
    simpa using ((tendsto_log_div.const_mul 2).add (tendsto_const_div 2)).add hk.abs
  have hexp : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h3 : Tendsto (fun x : ℝ => τ ^ 2 * (lam κ x / x) ^ 2 * (x ^ 2 * Real.exp (-x)) *
      (|(Real.log x + κ) / x + Real.log (lam κ x / x) / x - 1| + 5 / x)) atTop (𝓝 0) := by
    simpa using (((hu.pow 2).const_mul (τ ^ 2)).mul hexp).mul
      (((hk.add hlu').sub_const 1).abs.add (tendsto_const_div 5))
  have h4 : Tendsto (fun x : ℝ => Real.log x / x + Real.log (1 / x + τ * (lam κ x / x)) / x)
      atTop (𝓝 0) := by
    have h5 : Tendsto (fun x : ℝ => 1 / x + τ * (lam κ x / x)) atTop (𝓝 τ) := by
      simpa using (tendsto_const_div 1).add (hu.const_mul τ)
    have h6 := ((Real.continuousAt_log hτ.ne').tendsto.comp h5).div_atTop tendsto_id
    simpa using tendsto_log_div.add h6
  have h := ((((h1.const_mul τ).add (h2.const_mul (Real.pi * τ / 2))).add h3).add
    (h4.const_mul (3 * (Real.pi * τ / 2)))).add
      (tendsto_const_div ((Real.pi * τ / 2) ^ 2 * Real.exp (Real.pi * τ / 2)))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, log_lam_eq κ] with x hx hl
  obtain ⟨hl0, hl1⟩ := hl
  have e1 : lam κ x * (κ + Real.log (lam κ x) - x) + x ^ 2 =
      x * (Real.log (lam κ x / x) + (Real.log x + κ) ^ 2 / x +
        (Real.log x + κ) / x * Real.log (lam κ x / x)) := by
    rw [hl1]
    set v := Real.log (lam κ x / x)
    unfold lam
    field_simp
    ring
  have e2 : κ + Real.log (lam κ x) - x =
      x * ((Real.log x + κ) / x + Real.log (lam κ x / x) / x - 1) := by
    rw [hl1]
    set v := Real.log (lam κ x / x)
    field_simp
    ring
  have e3 : Real.log (1 + τ * lam κ x) =
      Real.log x + Real.log (1 / x + τ * (lam κ x / x)) := by
    rw [← Real.log_mul hx.ne' (by positivity)]
    congr 1
    field_simp
  have e4 : |Real.log x + κ| = x * |(Real.log x + κ) / x| := by
    rw [abs_div, abs_of_pos hx]
    field_simp
  unfold eps
  rw [← hκ, e1, e2, e3, e4, abs_mul, abs_mul, abs_of_pos hx]
  field_simp

/-- The error of the internal length vanishes. -/
private lemma tendsto_errI (r : ℝ) : Tendsto (fun x : ℝ => errI (Real.exp (x / 2)) x
    (Real.exp x / x ^ 2) (2 * Real.log x + 1) (r * x ^ 2 / Real.exp x) (Real.exp x))
    atTop (𝓝 0) := by
  have hp0 : Tendsto (fun x : ℝ => Real.exp (-(x / 2))) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_half 0
  have hp1 : Tendsto (fun x : ℝ => x * Real.exp (-(x / 2))) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_half 1
  have hp2 := tendsto_pow_mul_exp_half 2
  have hr' : Tendsto (fun x : ℝ => Real.exp (-(x / 2)) + 4 / x) atTop (𝓝 0) := by
    simpa using hp0.add (tendsto_const_div 4)
  have hD : Tendsto (fun x : ℝ => (2 * Real.log x + 1) * (Real.exp (-(x / 2)) + 4 / x))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (2 * (Real.log x / x) + 1 / x) *
        (x * Real.exp (-(x / 2)) + 4)) atTop (𝓝 0) := by
      simpa using ((tendsto_log_div.const_mul 2).add (tendsto_const_div 1)).mul (hp1.add_const 4)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  have h := ((((hp2.mul hp0).const_mul (2 * r)).add (hD.const_mul (6 * r))).add
    ((hp2.add (tendsto_const_div 4)).const_mul (6 * r))).add
    (((((hr'.const_mul (32 * r ^ 2)).add
      ((((hp1.const_mul 2).add (hp1.mul hp0)).mul hr').const_mul (8 * r ^ 2))).add
      ((hp2.mul hr').const_mul (4 * r ^ 2))).add
      (((hp2.mul hp0).mul hr').const_mul (2 * r ^ 2))).add (hr'.const_mul (2 * r ^ 2)))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hP := Real.exp_pos (x / 2)
  have e1 : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-(x / 2)) = 1 / Real.exp (x / 2) := by rw [Real.exp_neg, one_div]
  rw [e1, e2]
  unfold errI
  generalize Real.exp (x / 2) = p at hP
  field_simp
  ring

/-! ### The limits of the exponential functionals -/

private lemma hs_bounds {b : ℕ} (hb : 1 ≤ b) :
    Real.log b ≤ hs (b - 1) ∧ hs (b - 1) ≤ 1 + Real.log b ∧ Real.log b ≤ hs b ∧
      hs b ≤ 1 + Real.log b := by
  have h1 : Real.log (b - 1 + 1 : ℕ) ≤ hs (b - 1) := log_add_one_le_harmonic (b - 1)
  rw [Nat.sub_add_cancel hb] at h1
  have h2 : hs b ≤ 1 + Real.log b := harmonic_le_one_add_log b
  have h3 : hs (b - 1) ≤ hs b := by
    rw [hs_eq, hs_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => by positivity
  exact ⟨h1, h3.trans h2, h1.trans h3, h2⟩

private lemma driftHyp_exp (x : ℝ) : DriftHyp (Real.exp (x / 2)) x := fun b hb hm => by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  exact ((Real.le_log_iff_exp_le hb0).2 hm).trans (hs_bounds (by omega)).1

/-- Conditions on `x = log n` that hold for all large `n`. -/
private lemma eventually_scale : ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 0 ≤ Real.log x ∧
    Real.exp (x / 2) ≤ Real.exp x / x ^ 2 := by
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_pow_mul_exp_half 2).eventually (gt_mem_nhds zero_lt_one)] with x hx h
  have hx0 : 0 < x := by linarith
  refine ⟨hx, Real.log_nonneg (by linarith), ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h1 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by rw [← Real.exp_add]; simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h3 := Real.exp_pos (x / 2)
  calc x ^ 2 = x ^ 2 * Real.exp (-(x / 2)) * Real.exp (x / 2) := by rw [mul_assoc, h2, mul_one]
    _ ≤ 1 * Real.exp (x / 2) := by gcongr
    _ = _ := one_mul _

private lemma log_exp_div_sq {x : ℝ} (hx : 0 < x) :
    Real.log (Real.exp x / x ^ 2) = x - 2 * Real.log x := by
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
  push_cast
  ring

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The Laplace transform of the rescaled internal length. -/
private lemma tendsto_expFun_internal {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => expFun ((-(r * Real.log n ^ 2 / n) : ℝ) : ℂ)
      (fun π : SamplePartition n => (ib π).card) ⊥) atTop (𝓝 ((Real.exp (-r) : ℝ) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_errI r).comp tendsto_log_nat
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [tendsto_log_nat.eventually eventually_scale, eventually_ge_atTop 1]
    with n hn hn1
  obtain ⟨hx4, hlx, hmM⟩ := hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hexp : Real.exp (Real.log n) = n := Real.exp_log hn0
  simp only [Function.comp_apply]
  set x := Real.log n with hx
  have hx0 : 0 < x := by linarith
  have key := norm_expFun_internal_sub_le (n := n) hn1 (m := Real.exp (x / 2)) (l := x)
    (M := Real.exp x / x ^ 2) (D := 2 * Real.log x + 1) (x := r * x ^ 2 / Real.exp x)
    (driftHyp_exp x) hx4 (Real.exp_pos _).le (by positivity) hmM
    (by positivity) (by linarith) (fun b hb hbn => ?_) (fun b hb hbn hMb => ?_)
  · rw [hexp] at key ⊢
    have h1 : r * x ^ 2 / n * (n / x ^ 2) = r := by field_simp
    rw [h1] at key
    exact key
  · have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have h1 := (hs_bounds (b := b) (by omega)).2.1
    have h2 : Real.log b ≤ x := Real.log_le_log hb0 (by exact_mod_cast hbn)
    linarith
  · have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    obtain ⟨h1, h2, -, -⟩ := hs_bounds (b := b) (by omega)
    have h3 : Real.log b ≤ x := Real.log_le_log hb0 (by exact_mod_cast hbn)
    have h4 := Real.log_le_log (by positivity) hMb
    rw [log_exp_div_sq hx0] at h4
    rw [abs_le]
    constructor <;> linarith

private lemma tendsto_log_one_add_sq :
    Tendsto (fun x : ℝ => Real.log (1 + x ^ 2) / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log 2 / x + 2 * (Real.log x / x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div (Real.log 2)).add (tendsto_log_div.const_mul 2)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_nonneg (Real.log_nonneg (by nlinarith)) hx.le
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have h2 : Real.log (1 + x ^ 2) ≤ Real.log 2 + 2 * Real.log x := by
      have h3 : Real.log 2 + 2 * Real.log x = Real.log (2 * x ^ 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
      rw [h3]
      exact Real.log_le_log (by positivity) (by nlinarith)
    calc _ ≤ (Real.log 2 + 2 * Real.log x) / x := by gcongr
      _ = _ := by ring

/-- The error of the total length, as a function of `x = log n`. -/
private noncomputable def errL (s : ℂ) (τ x : ℝ) : ℝ :=
  ‖1 - Complex.exp (-((((Real.pi * τ / 2) / Real.exp x : ℝ) : ℂ) -
    s * ((τ * lam (Real.log τ) x / Real.exp x : ℝ) : ℂ)))‖ +
  2 * (((τ * lam (Real.log τ) x + Real.pi * τ / 2) * Real.exp (Real.pi * τ / 2) * x +
    τ * x ^ 2) / Real.exp x) * (Real.exp (x / 2) + 4 / x * (Real.exp x / x ^ 2)) +
  2 * (eps τ x / Real.exp x) * (Real.exp (x / 2) + 4 / x * Real.exp x) +
  8 * (4 / x * Real.log (1 + x ^ 2))

private lemma tendsto_scale_a (τ κ : ℝ) :
    Tendsto (fun x : ℝ => τ * lam κ x / Real.exp x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := ((tendsto_lam_div κ).const_mul τ).mul h1
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.exp_neg]
  field_simp

private lemma tendsto_errL (s : ℂ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (errL s τ) atTop (𝓝 0) := by
  have ha := tendsto_scale_a τ (Real.log τ)
  have hg : Tendsto (fun x : ℝ => (Real.pi * τ / 2) / Real.exp x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
  have h1 : Tendsto (fun x : ℝ => ‖1 - Complex.exp (-((((Real.pi * τ / 2) / Real.exp x : ℝ) : ℂ) -
      s * ((τ * lam (Real.log τ) x / Real.exp x : ℝ) : ℂ)))‖) atTop (𝓝 0) := by
    have hc : Continuous fun p : ℝ × ℝ => ‖1 - Complex.exp (-((p.1 : ℂ) - s * (p.2 : ℂ)))‖ := by
      fun_prop
    have := (hc.tendsto (0, 0)).comp (hg.prodMk_nhds ha)
    simpa [Function.comp_def] using this
  have hp1 : Tendsto (fun x : ℝ => x * Real.exp (-(x / 2))) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_half 1
  have h2 : Tendsto (fun x : ℝ => 2 * ((τ * (lam (Real.log τ) x / x) + Real.pi * τ / 2 / x) *
      Real.exp (Real.pi * τ / 2) + τ) * (x ^ 2 * Real.exp (-(x / 2)) + 4 / x)) atTop (𝓝 0) := by
    simpa using (((((tendsto_lam_div (Real.log τ)).const_mul τ).add
      (tendsto_const_div (Real.pi * τ / 2))).mul_const (Real.exp (Real.pi * τ / 2))).add_const τ
        |>.const_mul 2).mul ((tendsto_pow_mul_exp_half 2).add (tendsto_const_div 4))
  have h3 : Tendsto (fun x : ℝ => 2 * (eps τ x / x) * (x * Real.exp (-(x / 2)) + 4))
      atTop (𝓝 0) := by
    simpa using ((tendsto_eps hτ).const_mul 2).mul (hp1.add_const 4)
  have h4 : Tendsto (fun x : ℝ => 32 * (Real.log (1 + x ^ 2) / x)) atTop (𝓝 0) := by
    simpa using tendsto_log_one_add_sq.const_mul 32
  have h := ((h1.add h2).add h3).add h4
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e1 : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-(x / 2)) = 1 / Real.exp (x / 2) := by rw [Real.exp_neg, one_div]
  unfold errL
  congr 1
  · congr 1
    · congr 1
      rw [e2, e1]
      field_simp
    · rw [e2, e1]
      field_simp
  · ring

/-- The characteristic function of the rescaled total length, before centering. -/
private lemma tendsto_expFun_total {s : ℂ} (hs' : s = Complex.I ∨ s = -Complex.I) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => expFun (s * ((τ * Real.log n ^ 2 / n : ℝ) : ℂ))
      (fun π : SamplePartition n => π.parts.card) ⊥ -
        Complex.exp (-((Real.pi * τ / 2 : ℝ) : ℂ) +
          s * ((τ * lam (Real.log τ) (Real.log n) : ℝ) : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    ((tendsto_errL s hτ).comp tendsto_log_nat)
  filter_upwards [tendsto_log_nat.eventually eventually_scale, eventually_ge_atTop 1,
    tendsto_log_nat.eventually (log_lam_eq (Real.log τ)),
    tendsto_log_nat.eventually ((tendsto_scale_a τ (Real.log τ)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))]
    with n hn hn1 hl ha2
  obtain ⟨hx4, hlx, hmM⟩ := hn
  obtain ⟨hl0, -⟩ := hl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hexp : Real.exp (Real.log n) = n := Real.exp_log hn0
  simp only [Function.comp_apply]
  set x := Real.log n with hx
  have hx0 : 0 < x := by linarith
  set Λ := lam (Real.log τ) x with hΛ
  set D := Real.exp (Real.pi * τ / 2) with hDdef
  have hπ := Real.pi_pos
  rw [hexp] at ha2 hmM
  have hreS : s.re = 0 := by rcases hs' with rfl | rfl <;> simp
  have hsn : ‖s‖ = 1 := by rcases hs' with rfl | rfl <;> simp
  have hss : s * s = -1 := by rcases hs' with rfl | rfl <;> simp
  set a : ℝ := τ * Λ / n with ha
  set g : ℝ := Real.pi * τ / 2 / n with hg
  have ha0 : 0 < a := by positivity
  have hg0 : 0 ≤ g := by positivity
  set z : ℂ := s * ((τ * x ^ 2 / n : ℝ) : ℂ) with hz
  have hzn : ‖z‖ = τ * x ^ 2 / n := by
    rw [hz, norm_mul, hsn, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hgc : ∀ c : ℕ, c + 1 ≤ n → Real.exp (g * c) ≤ D := fun c hc => by
    rw [hDdef]
    gcongr
    have : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
    calc g * c ≤ g * n := by gcongr
      _ = _ := by rw [hg]; field_simp
  have hlogc : ∀ c : ℕ, c + 1 ≤ n → Real.log ((c + 1 : ℕ) : ℝ) ≤ x := fun c hc =>
    Real.log_le_log (by positivity) (by exact_mod_cast hc)
  have key := norm_expFun_total_sub_le (n := n) hn1 (m := Real.exp (x / 2)) (l := x)
    (M := n / x ^ 2) (C₁ := ((τ * Λ + Real.pi * τ / 2) * D * x + τ * x ^ 2) / n)
    (C₂ := eps τ x / n) (w := (g : ℂ) - s * (a : ℂ)) (z := z)
    (driftHyp_exp x) hx4 (Real.exp_pos _).le (by positivity) hmM
    (by simp [hreS, hg0]) (by rw [hz, Complex.re_mul_ofReal, hreS, zero_mul]) (by positivity)
    ?_ ?_ ?_
  · have h1 : -(((g : ℂ) - s * (a : ℂ)) * (n : ℂ)) =
        -((Real.pi * τ / 2 : ℝ) : ℂ) + s * ((τ * Λ : ℝ) : ℂ) := by
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      rw [hg, ha]
      push_cast
      field_simp
      ring
    have h2 : (n : ℝ) / (n / x ^ 2) = x ^ 2 := by field_simp
    rw [h1, h2] at key
    unfold errL
    rw [hexp]
    exact key
  · have hlogt : 0 ≤ Real.log (1 + τ * Λ) := Real.log_nonneg (by
      have : 0 < τ * Λ := by positivity
      linarith)
    unfold eps
    rw [← hΛ]
    positivity
  · intro c hc1 hcn
    have h1 := norm_jsum_le hs' ha0 hg0 c
    have h2 := (hs_bounds (b := c + 1) (by omega)).2.2.2
    have h3 : hs (c + 1) - 1 ≤ x := by linarith [hlogc c hcn]
    have h4 : 0 ≤ hs (c + 1) - 1 := by linarith [hs_ge_one (m := c + 1) (by omega)]
    refine (norm_add_le _ _).trans ?_
    rw [hzn]
    calc _ ≤ (a + g) * D * x + τ * x ^ 2 / n := by
          gcongr
          refine h1.trans ?_
          gcongr
          exact hgc c hcn
      _ = _ := by rw [ha, hg]; field_simp
  · intro c hc1 hcn hMc
    have hcn' : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
    have h1 := norm_jsum_sub_le hs' ha0 ha2.le hg0 c
    obtain ⟨-, -, h2, h3⟩ := hs_bounds (b := c + 1) (by omega)
    have h4 := hlogc c hcn
    have h5 : x - 2 * Real.log x ≤ Real.log ((c + 1 : ℕ) : ℝ) := by
      rw [← log_exp_div_sq hx0, hexp]
      refine Real.log_le_log (by positivity) ?_
      push_cast
      exact hMc
    have hla : Real.log a = Real.log τ + Real.log Λ - x := by
      rw [ha, Real.log_div (by positivity) hn0.ne', Real.log_mul hτ.ne' hl0.ne']
    set lead : ℂ := (s * a) * (Real.log a + s * (Real.pi / 2 : ℝ)) +
      ((g * (hs (c + 1) - 1) : ℝ) : ℂ) with hlead
    have h6 : lead + z = s * ((τ / n * (Λ * (Real.log τ + Real.log Λ - x) + x ^ 2) : ℝ) : ℂ) +
        ((Real.pi * τ / 2 / n * (hs (c + 1) - 1 - Λ) : ℝ) : ℂ) := by
      rw [hlead, hz, hla, ha, hg]
      push_cast
      linear_combination ((τ * Λ / n) * (Real.pi / 2) : ℂ) * hss
    have h7 : ‖lead + z‖ ≤ τ / n * |Λ * (Real.log τ + Real.log Λ - x) + x ^ 2| +
        Real.pi * τ / 2 / n * (2 * Real.log x + 2 + |Real.log x + Real.log τ|) := by
      rw [h6]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hsn, one_mul, Complex.norm_real, Complex.norm_real, norm_mul, norm_mul,
        Real.norm_of_nonneg (show 0 ≤ τ / n by positivity),
        Real.norm_of_nonneg (show 0 ≤ Real.pi * τ / 2 / n by positivity), Real.norm_eq_abs,
        Real.norm_eq_abs]
      gcongr
      have h8 : hs (c + 1) - 1 - Λ = (hs (c + 1) - 1 - x) - (Real.log x + Real.log τ) := by
        rw [hΛ, lam]
        ring
      rw [h8]
      refine (abs_sub _ _).trans ?_
      gcongr
      rw [abs_le]
      constructor <;> linarith
    have h9 : Real.log (1 + a * c) ≤ Real.log (1 + τ * Λ) := by
      refine Real.log_le_log (by positivity) ?_
      have : a * c ≤ a * n := by gcongr
      have h10 : a * n = τ * Λ := by rw [ha]; field_simp
      linarith
    have h11 : jsum ((g : ℂ) - s * a) c + z = (jsum ((g : ℂ) - s * a) c - lead) + (lead + z) := by
      ring
    rw [h11]
    refine (norm_add_le _ _).trans ((add_le_add h1 h7).trans ?_)
    have h12 : g ^ 2 * Real.exp (g * c) * c ≤ g ^ 2 * D * n := by
      gcongr
      exact hgc c hcn
    have h13 : 3 * g * Real.log (1 + a * c) ≤ 3 * g * Real.log (1 + τ * Λ) := by gcongr
    have h14 : 2 / ((c : ℝ) + 1) + a ^ 2 * (|Real.log a| + 5) + 3 * g * Real.log (1 + τ * Λ) +
        g ^ 2 * D * n + (τ / n * |Λ * (Real.log τ + Real.log Λ - x) + x ^ 2| +
        Real.pi * τ / 2 / n * (2 * Real.log x + 2 + |Real.log x + Real.log τ|)) =
        2 / ((c : ℝ) + 1) + eps τ x / n := by
      unfold eps
      rw [← hΛ, ← hDdef, hla, Real.exp_neg, hexp, ha, hg]
      field_simp
      ring
    linarith

/-! ### Convergence in probability of the internal length -/

/-- Convergence in probability to `1` from two Laplace transforms. -/
private lemma tendsto_meas_of_laplace {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)] {V : ∀ n, Ω n → ℝ}
    (hV : ∀ n, Measurable (V n)) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (h1 : Tendsto (fun n => ∫ ω, Real.exp (-V n ω) ∂Pr n) atTop (𝓝 (Real.exp (-1))))
    (h2 : Tendsto (fun n => ∫ ω, Real.exp (-(2 * V n ω)) ∂Pr n) atTop (𝓝 (Real.exp (-2))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Pr n {ω | ε ≤ |V n ω - 1|}) atTop (𝓝 0) := by
  set e : ℝ := Real.exp (-1) with he
  have he0 : 0 < e := Real.exp_pos _
  have he2 : Real.exp (-2) = e ^ 2 := by
    rw [he, ← Real.exp_nat_mul]
    congr 1
    norm_num
  set f : ∀ n, Ω n → ℝ := fun n ω => (Real.exp (-V n ω) - e) ^ 2 with hf
  have hi1 : ∀ n, Integrable (fun ω => Real.exp (-V n ω)) (Pr n) := fun n =>
    Integrable.of_bound (by have := hV n; fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith [hV0 n ω]))
  have hi2 : ∀ n, Integrable (fun ω => Real.exp (-(2 * V n ω))) (Pr n) := fun n =>
    Integrable.of_bound (by have := hV n; fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith [hV0 n ω]))
  have hfe : ∀ n, f n = fun ω => Real.exp (-(2 * V n ω)) - 2 * e * Real.exp (-V n ω) + e ^ 2 :=
    fun n => by
      funext ω
      have : Real.exp (-(2 * V n ω)) = Real.exp (-V n ω) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [hf, this]
      ring
  have hfi : ∀ n, Integrable (f n) (Pr n) := fun n => by
    rw [hfe]
    exact ((hi2 n).sub ((hi1 n).const_mul _)).add (integrable_const _)
  have hfl : Tendsto (fun n => ∫ ω, f n ω ∂Pr n) atTop (𝓝 0) := by
    have h3 : ∀ n, ∫ ω, f n ω ∂Pr n = ∫ ω, Real.exp (-(2 * V n ω)) ∂Pr n -
        2 * e * ∫ ω, Real.exp (-V n ω) ∂Pr n + e ^ 2 := fun n => by
      have e1 := integral_sub (hi2 n) ((hi1 n).const_mul (2 * e))
      have e2 := integral_add (μ := Pr n)
        (f := fun ω => Real.exp (-(2 * V n ω)) - 2 * e * Real.exp (-V n ω)) (g := fun _ => e ^ 2)
        ((hi2 n).sub ((hi1 n).const_mul (2 * e))) (integrable_const _)
      rw [integral_const_mul] at e1
      rw [hfe]
      refine e2.trans ?_
      rw [e1]
      simp
    simp only [h3]
    have := (h2.sub (h1.const_mul (2 * e))).add_const (e ^ 2)
    rw [he2] at this
    convert! this using 2
    ring
  set k : ℝ := (e * (1 - Real.exp (-ε))) ^ 2 with hk
  have hε1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hk0 : 0 < k := by
    have : 0 < 1 - Real.exp (-ε) := by linarith
    positivity
  have hsub : ∀ n, {ω | ε ≤ |V n ω - 1|} ⊆ {ω | k ≤ f n ω} := fun n ω hω => by
    have hω' : ε ≤ |V n ω - 1| := hω
    have h0 : 0 ≤ e * (1 - Real.exp (-ε)) := by
      have : 0 < 1 - Real.exp (-ε) := by linarith
      positivity
    have h5 : e * (1 - Real.exp (-ε)) ≤ |Real.exp (-V n ω) - e| := by
      have h6 : Real.exp (-V n ω) = e * Real.exp (-(V n ω - 1)) := by
        rw [he, ← Real.exp_add]
        congr 1
        ring
      rw [h6, show e * Real.exp (-(V n ω - 1)) - e = e * (Real.exp (-(V n ω - 1)) - 1) by ring,
        abs_mul, abs_of_pos he0]
      gcongr
      rcases le_abs.1 hω' with h | h
      · have h7 : Real.exp (-(V n ω - 1)) ≤ Real.exp (-ε) := Real.exp_le_exp.2 (by linarith)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h7 := Real.add_one_le_exp (-(V n ω - 1))
        have h8 := Real.add_one_le_exp (-ε)
        rw [abs_of_nonneg (by linarith)]
        linarith
    change k ≤ (Real.exp (-V n ω) - e) ^ 2
    rw [hk, ← sq_abs (Real.exp (-V n ω) - e)]
    gcongr
  have hreal : Tendsto (fun n => (Pr n).real {ω | k ≤ f n ω}) atTop (𝓝 0) := by
    have h4 := hfl.div_const k
    rw [zero_div] at h4
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h4
    rw [le_div_iff₀ hk0, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hfi n) k
  have h9 : Tendsto (fun n => Pr n {ω | k ≤ f n ω}) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hreal
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h9
    (fun n => zero_le) fun n => measure_mono (hsub n)

/-! ### Convergence in distribution through characteristic functions -/

private lemma charFun_map_eq {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {X : Ω → ℝ}
    (hX : Measurable X) (t : ℝ) :
    charFun (Q.map X) t = ∫ ω, Complex.exp ((t * X ω : ℝ) * Complex.I) ∂Q := by
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  push_cast
  rfl

/-- A shift by an amount that converges in probability to the constant `c`. -/
private lemma tendsto_charFun_perturb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)] {X Y : ∀ n, Ω n → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (c : ℝ)
    (h : ∀ δ > 0, Tendsto (fun n => Pr n {ω | δ ≤ |Y n ω - X n ω - c|}) atTop (𝓝 0)) {t : ℝ}
    {φ : ℂ} (hφ : Tendsto (fun n => charFun ((Pr n).map (X n)) t) atTop (𝓝 φ)) :
    Tendsto (fun n => charFun ((Pr n).map (Y n)) t) atTop
      (𝓝 (Complex.exp ((t * c : ℝ) * Complex.I) * φ)) := by
  have h1 := hφ.const_mul (Complex.exp ((t * c : ℝ) * Complex.I))
  suffices h2 : Tendsto (fun n => charFun ((Pr n).map (Y n)) t -
      Complex.exp ((t * c : ℝ) * Complex.I) * charFun ((Pr n).map (X n)) t) atTop (𝓝 0) by
    simpa using h2.add h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (|t| + 1)) with hδ
  have ht0 : 0 < |t| + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hreal : Tendsto (fun n => (Pr n).real {ω | δ ≤ |Y n ω - X n ω - c|}) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h δ hδ0)
    rw [ENNReal.toReal_zero] at h3
    exact h3
  filter_upwards [hreal.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity))] with n hn
  rw [dist_zero_right, charFun_map_eq _ (hY n), charFun_map_eq _ (hX n), ← integral_const_mul,
    ← integral_sub]
  rotate_left
  · exact Integrable.of_bound (by have := hY n; fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
  · exact Integrable.of_bound (by have := hX n; fun_prop) 1 (ae_of_all _ fun ω => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul])
  set S : Set (Ω n) := {ω | δ ≤ |Y n ω - X n ω - c|} with hS
  have hSm : MeasurableSet S := by
    have := hX n
    have := hY n
    exact measurableSet_le measurable_const (by fun_prop)
  have hpt : ∀ ω, ‖Complex.exp ((t * Y n ω : ℝ) * Complex.I) -
      Complex.exp ((t * c : ℝ) * Complex.I) * Complex.exp ((t * X n ω : ℝ) * Complex.I)‖ ≤
        |t| * δ + S.indicator (fun _ => (2 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I]
      have : 0 ≤ |t| * δ := by positivity
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      have h3 : |Y n ω - X n ω - c| ≤ δ := le_of_lt (not_le.1 hω)
      have h4 : Complex.exp ((t * Y n ω : ℝ) * Complex.I) - Complex.exp ((t * c : ℝ) * Complex.I) *
          Complex.exp ((t * X n ω : ℝ) * Complex.I) = Complex.exp ((t * c + t * X n ω : ℝ) *
            Complex.I) * (Complex.exp (Complex.I * ((t * (Y n ω - X n ω - c) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      rw [h4, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
  have hgi : Integrable (fun ω => |t| * δ + S.indicator (fun _ => (2 : ℝ)) ω) (Pr n) :=
    (integrable_const _).add ((integrable_const _).indicator hSm)
  calc _ ≤ ∫ ω, (|t| * δ + S.indicator (fun _ => (2 : ℝ)) ω) ∂Pr n :=
        norm_integral_le_of_norm_le hgi (ae_of_all _ hpt)
    _ = |t| * δ + 2 * (Pr n).real S := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hSm),
          integral_indicator hSm]
        simp [mul_comm]
    _ < ε := by
        have h5 : |t| * δ ≤ ε / 2 := by
          rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg t]
        linarith

/-- The limiting characteristic function. -/
private noncomputable def phiZ (θ : ℝ) : ℂ :=
  Complex.exp (-↑(Real.pi / 2 * |θ|) + ↑(θ * Real.log |θ|) * Complex.I)

private lemma continuous_phiZ : Continuous phiZ := by
  have h1 : Continuous fun θ : ℝ => θ * Real.log |θ| := by
    simpa only [Real.log_abs] using Real.continuous_mul_log
  unfold phiZ
  fun_prop

/-! ### The branch lengths and the mutation counts -/

private lemma totalLength_eq (n : ℕ) (ω : Steps n) :
    totalLength volume n ω = len (fun π : SamplePartition n => π.parts.card) ⊥ ω := rfl

private lemma internalLength_eq (n : ℕ) (ω : Steps n) :
    internalLength volume n ω = len (fun π : SamplePartition n => (ib π).card) ⊥ ω := rfl

private lemma lintegral_total_le (hn : 0 < n) :
    ∫⁻ ω, totalLength volume n ω ∂inputMeasure volume n ≤ 2 * n := by
  have := lintegral_len_le hn (r := fun π : SamplePartition n => π.parts.card)
    (fun _ => le_rfl) _ ⊥ rfl
  rwa [bot_card n] at this

private lemma ae_total_lt_top (hn : 0 < n) :
    ∀ᵐ ω ∂inputMeasure volume n, totalLength volume n ω < ∞ :=
  ae_lt_top (measurable_totalLength volume n)
    (ne_top_of_le_ne_top (by finiteness) (lintegral_total_le hn))

/-- The scaling factor of the branch lengths. -/
private noncomputable def cs (n : ℕ) : ℝ := Real.log n ^ 2 / n

private lemma cs_nonneg (n : ℕ) : 0 ≤ cs n := by unfold cs; positivity

private lemma internal_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => inputMeasure volume n
      {ω | ε ≤ |cs n * (internalLength volume n ω).toReal - 1|}) atTop (𝓝 0) := by
  have hL : ∀ r : ℝ, 0 ≤ r → Tendsto (fun n : ℕ => ∫ ω, Real.exp (-(r *
      (cs n * (internalLength volume n ω).toReal))) ∂inputMeasure volume n) atTop
        (𝓝 (Real.exp (-r))) := fun r hr => by
    have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_expFun_internal hr)
    rw [Complex.ofReal_re] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, expFun]
    have h2 : ∀ ω : Steps n, Complex.exp (((-(r * Real.log n ^ 2 / n) : ℝ) : ℂ) *
        ((len (fun π : SamplePartition n => (ib π).card) ⊥ ω).toReal : ℂ)) =
        ((Real.exp (-(r * (cs n * (internalLength volume n ω).toReal))) : ℝ) : ℂ) := fun ω => by
      rw [internalLength_eq, Complex.ofReal_exp]
      congr 1
      unfold cs
      push_cast
      ring
    simp only [h2]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  refine tendsto_meas_of_laplace (fun n => inputMeasure volume n)
    (V := fun n ω => cs n * (internalLength volume n ω).toReal)
    (fun n => (measurable_internalLength volume n).ennreal_toReal.const_mul _)
    (fun n ω => mul_nonneg (cs_nonneg n) ENNReal.toReal_nonneg) ?_ ?_ hε
  · simpa only [one_mul] using hL 1 zero_le_one
  · exact hL 2 zero_le_two

/-- The centered and rescaled total length. -/
private noncomputable def XL (n : ℕ) (ω : Steps n) : ℝ :=
  cs n * (totalLength volume n ω).toReal - Real.log n - Real.log (Real.log n)

private lemma measurable_XL (n : ℕ) : Measurable (XL n) :=
  (((measurable_totalLength volume n).ennreal_toReal.const_mul _).sub_const _).sub_const _

/-- The characteristic functions of the centered total length converge. -/
private lemma tendsto_charFun_XL (t : ℝ) :
    Tendsto (fun n : ℕ => charFun ((inputMeasure volume n).map (XL n)) t) atTop
      (𝓝 (phiZ t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 : ∀ n : ℕ, charFun ((inputMeasure volume n).map (XL n)) 0 = phiZ 0 := fun n => by
      have : IsProbabilityMeasure ((inputMeasure volume n).map (XL n)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_XL n).aemeasurable).2 inferInstance
      rw [charFun_zero, phiZ]
      simp
    simp only [h1]
    exact tendsto_const_nhds
  · have hτ : 0 < |t| := abs_pos.2 ht
    obtain ⟨s, hs, hst⟩ : ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
        s * (|t| : ℝ) = t * Complex.I := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact ⟨-Complex.I, Or.inr rfl, by rw [abs_of_neg h]; push_cast; ring⟩
      · exact ⟨Complex.I, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
    have h1 := tendsto_expFun_total hs hτ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_zero_iff_norm_tendsto_zero.1 h1).congr fun n => ?_
    set u : ℝ := t * (-Real.log n - Real.log (Real.log n)) with hu
    have h2 : charFun ((inputMeasure volume n).map (XL n)) t = Complex.exp ((u : ℝ) * Complex.I) *
        expFun (s * ((|t| * Real.log n ^ 2 / n : ℝ) : ℂ))
          (fun π : SamplePartition n => π.parts.card) ⊥ := by
      rw [charFun_map_eq _ (measurable_XL n), expFun, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      rw [← Complex.exp_add, ← totalLength_eq]
      congr 1
      have h3 : s * ((|t| * Real.log n ^ 2 / n : ℝ) : ℂ) = s * (|t| : ℝ) * (cs n : ℂ) := by
        unfold cs
        push_cast
        ring
      rw [h3, hst, hu, XL]
      push_cast
      ring
    have h4 : phiZ t = Complex.exp ((u : ℝ) * Complex.I) *
        Complex.exp (-((Real.pi * |t| / 2 : ℝ) : ℂ) +
          s * ((|t| * lam (Real.log |t|) (Real.log n) : ℝ) : ℂ)) := by
      rw [phiZ, ← Complex.exp_add]
      congr 1
      have h5 : s * ((|t| * lam (Real.log |t|) (Real.log n) : ℝ) : ℂ) =
          s * (|t| : ℝ) * (lam (Real.log |t|) (Real.log n) : ℂ) := by
        push_cast
        ring
      rw [h5, hst, hu, lam]
      push_cast
      ring
    rw [h2, h4, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The characteristic function of an affine image. -/
private lemma charFun_affine {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {X : Ω → ℝ}
    (hX : Measurable X) (a b t : ℝ) :
    charFun (Q.map fun ω => a * (X ω + b)) t =
      Complex.exp ((t * (a * b) : ℝ) * Complex.I) * charFun (Q.map X) (t * a) := by
  rw [charFun_map_eq _ ((hX.add_const b).const_mul a), charFun_map_eq _ hX, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Convergence in distribution to an affine image of the limit law. -/
private lemma tendsto_dist_affine {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)] {X Y : ∀ n, Ω n → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (a : ℝ)
    (h : ∀ δ > 0, Tendsto (fun n => Pr n {ω | δ ≤ |Y n ω - a * X n ω - -a|}) atTop (𝓝 0))
    {ν : ProbabilityMeasure ℝ} (hν : ∀ t, charFun (ν : Measure ℝ) t = phiZ t)
    (hφ : ∀ t, Tendsto (fun n => charFun ((Pr n).map (X n)) t) atTop (𝓝 (phiZ t))) :
    TendstoInDistribution Y atTop (fun z => a * (z - 1)) Pr (ν : Measure ℝ) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hY n).aemeasurable)
    (by fun_prop) fun t => ?_
  have h1 : charFun ((ν : Measure ℝ).map fun z => a * (z - 1)) t =
      Complex.exp ((t * -a : ℝ) * Complex.I) * phiZ (t * a) := by
    have := charFun_affine (ν : Measure ℝ) measurable_id a (-1) t
    simp only [id, ← sub_eq_add_neg, mul_neg, mul_one] at this
    rw [this, ← hν]
    simp
  rw [h1]
  refine tendsto_charFun_perturb Pr (X := fun n ω => a * X n ω) (fun n => (hX n).const_mul a) hY
    (-a) h ?_
  refine (hφ (t * a)).congr fun n => ?_
  have := charFun_affine (Pr n) (hX n) a 0 t
  simpa using this.symm

/-! ### Mutations -/

private lemma mutation_fst (n : ℕ) (μ : ℝ≥0) {S : Set (Steps n)} (hS : MeasurableSet S) :
    mutationMeasure volume n μ {p | p.1 ∈ S} = inputMeasure volume n S := by
  have h := Measure.fst_compProd (inputMeasure volume n) (mutationKernel volume n μ)
  have h2 : (mutationMeasure volume n μ).fst S = inputMeasure volume n S := by
    rw [mutationMeasure, h]
  rwa [Measure.fst_apply hS] at h2

/-- Chebyshev's inequality for a Poisson count. -/
private lemma poisson_cheb (r : ℝ≥0) {c δ : ℝ} (hδ : 0 < δ) :
    poissonMeasure r {k : ℕ | δ ≤ |c * (k : ℝ) - c * r|} ≤
      ENNReal.ofReal (c ^ 2 / δ ^ 2) * r := by
  have hm : MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure r)
  have h1 := meas_ge_le_variance_div_sq (μ := poissonMeasure r) (X := fun k : ℕ => c * (k : ℝ))
    (hm.const_mul c) hδ
  rw [variance_const_mul, integral_const_mul, integral_natCast_poissonMeasure,
    variance_natCast_poissonMeasure] at h1
  refine h1.trans (le_of_eq ?_)
  rw [mul_div_right_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]

private lemma tendsto_cheb (μ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (cs n ^ 2 / δ ^ 2) * (μ * (2 * (n : ℝ≥0∞)))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (2 * μ / δ ^ 2) * (x ^ 4 * Real.exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (2 * (μ : ℝ) / δ ^ 2)
  have h2 := ENNReal.tendsto_ofReal (h1.comp tendsto_log_nat)
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul μ.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.exp_neg, Real.exp_log hn0, cs]
  field_simp

/-- The counts are close to their conditional means. -/
private lemma mutation_close (μ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (π₀ : ℕ × ℕ → ℕ) (hπ : Measurable π₀) (ℓ : ∀ n : ℕ, (Steps n) → ℝ≥0∞)
    (hℓ : ∀ n, Measurable (ℓ n)) (hle : ∀ n ω, ℓ n ω ≤ totalLength volume n ω)
    (hk : ∀ n ω, (mutationKernel volume n μ ω).map π₀ = poissonMeasure (μ * (ℓ n ω).toNNReal)) :
    Tendsto (fun n : ℕ => mutationMeasure volume n μ
      {p | δ ≤ |cs n * (π₀ p.2 : ℝ) - cs n * (μ * (ℓ n p.1).toReal)|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_cheb μ hδ)
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm : MeasurableSet {p : (Steps n) × (ℕ × ℕ) |
      δ ≤ |cs n * (π₀ p.2 : ℝ) - cs n * (μ * (ℓ n p.1).toReal)|} := by
    have h1 : Measurable fun p : (Steps n) × (ℕ × ℕ) => (π₀ p.2 : ℝ) :=
      measurable_from_nat.comp (hπ.comp measurable_snd)
    have h2 : Measurable fun p : (Steps n) × (ℕ × ℕ) => (ℓ n p.1).toReal :=
      ((hℓ n).comp measurable_fst).ennreal_toReal
    exact measurableSet_le measurable_const (by fun_prop)
  rw [mutationMeasure, Measure.compProd_apply hm]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (cs n ^ 2 / δ ^ 2) * (μ * totalLength volume n ω)
        ∂inputMeasure volume n := by
        refine lintegral_mono fun ω => ?_
        have h3 := poisson_cheb (μ * (ℓ n ω).toNNReal) (c := cs n) hδ
        rw [← hk, Measure.map_apply hπ (DiscreteMeasurableSpace.forall_measurableSet _)] at h3
        refine le_trans (le_of_eq ?_) (h3.trans ?_)
        · congr 1
        · rw [ENNReal.coe_mul]
          gcongr
          exact ENNReal.coe_toNNReal_le_self.trans (hle n ω)
    _ ≤ _ := by
        rw [lintegral_const_mul _ ((measurable_totalLength volume n).const_mul _),
          lintegral_const_mul _ (measurable_totalLength volume n)]
        gcongr
        exact lintegral_total_le hn

/-- **Total, internal and external lengths of the Bolthausen–Sznitman coalescent** (Kersting,
Pardo and Siri-Jégousse 2014, Theorem 1, Corollary 1 and Proposition 2). For the
Bolthausen–Sznitman coalescent (`Λ = volume` on `[0, 1]`) of a sample of `n` genes, let `I⁽ⁿ⁾`
and `E⁽ⁿ⁾` be the internal and external branch lengths (`internalLength`, `externalLength`,
read in `ℝ` through `ENNReal.toReal`), functions of the steps of law `inputMeasure volume n`,
and let `μ ≥ 0` be a mutation rate per unit branch length (the source takes `μ > 0`; at `μ = 0`
there are no mutations and part 3 holds trivially). Under `mutationMeasure volume n μ`,
whose points are `(ω, (M_I⁽ⁿ⁾, M_E⁽ⁿ⁾))`, given the genealogy `ω` the numbers of mutations on the
internal and on the external branches are independent Poisson counts with means `μ I⁽ⁿ⁾(ω)` and
`μ E⁽ⁿ⁾(ω)` (`mutationKernel`, which reads an infinite length as `0`; the lengths are finite
almost surely here, as the module documentation explains). Then there is a probability measure
`ν` on `ℝ` with characteristic function `exp (-(π / 2) |θ| + iθ log |θ|)`, the law of the stable
random variable `Z` of index `1` (not strictly stable), such that, as `n → ∞`:

1. `(log n)² / n · I⁽ⁿ⁾ → 1` in probability: for every `ε > 0`,
   `P(|(log n)² / n · I⁽ⁿ⁾ - 1| ≥ ε) → 0`;
2. `(log n)² / n · E⁽ⁿ⁾ - log n - log log n` converges in distribution to `Z - 1`;
3. `(log n)² / n · M_I⁽ⁿ⁾ → μ` in probability, and
   `(log n)² / n · M_E⁽ⁿ⁾ - μ log n - μ log log n` converges in distribution to `μ (Z - 1)`.

The statement asserts the existence of such a `ν`. That `ν` is unique, as a characteristic
function determines its law (`MeasureTheory.Measure.ext_of_charFun`), is a consequence and not
part of the statement. At `n ≤ 1` the conventions `Real.log 0 = 0` and `x / 0 = 0` apply; they
concern finitely many `n` and do not affect the limits.

Source: G. Kersting, J. C. Pardo and A. Siri-Jégousse, "Total internal and external lengths of
the Bolthausen-Sznitman coalescent", J. Appl. Probab. 51A (2014), 73–86,
doi:10.1239/jap/1417528468, Theorem 1, Corollary 1 and Proposition 2 (Theorem 1.1,
Corollary 1.2 and Proposition 3.1 of the preprint arXiv:1302.1463). -/
public theorem tendsto_internalLength_externalLength (μ : ℝ≥0) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ θ : ℝ, charFun (ν : Measure ℝ) θ =
        Complex.exp (-↑(Real.pi / 2 * |θ|) + ↑(θ * Real.log |θ|) * Complex.I)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ => inputMeasure volume n
        {ω | ε ≤ |Real.log n ^ 2 / n * (internalLength volume n ω).toReal - 1|})
        atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.log n ^ 2 / n * (externalLength volume n ω).toReal -
          Real.log n - Real.log (Real.log n))
        atTop (fun z => z - 1) (inputMeasure volume) (ν : Measure ℝ) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ => mutationMeasure volume n μ
        {p | ε ≤ |Real.log n ^ 2 / n * (p.2.1 : ℝ) - μ|})
        atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) p => Real.log n ^ 2 / n * (p.2.2 : ℝ) - μ * Real.log n -
          μ * Real.log (Real.log n))
        atTop (fun z => μ * (z - 1)) (fun n => mutationMeasure volume n μ) (ν : Measure ℝ) := by
  have hprob : ∀ n, IsProbabilityMeasure ((inputMeasure volume n).map (XL n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (measurable_XL n).aemeasurable).2 inferInstance
  obtain ⟨ν, hφ, -⟩ := CDIS.exists_tendsto_of_tendsto_charFun
    (μ := fun n => ⟨(inputMeasure volume n).map (XL n), hprob n⟩) continuous_phiZ.continuousAt
    tendsto_charFun_XL
  have hν : ∀ t, charFun (ν : Measure ℝ) t = phiZ t := congrFun hφ
  have hI := fun (ε : ℝ) (hε : 0 < ε) => internal_tendsto hε
  have hmI : ∀ n, Measurable fun ω : Steps n => (internalLength volume n ω).toReal := fun n =>
    (measurable_internalLength volume n).ennreal_toReal
  have hmE : ∀ n, Measurable fun ω : Steps n => (externalLength volume n ω).toReal := fun n =>
    (measurable_externalLength volume n).ennreal_toReal
  have hadd : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂inputMeasure volume n, (totalLength volume n ω).toReal =
      (internalLength volume n ω).toReal + (externalLength volume n ω).toReal := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [ae_total_lt_top hn] with ω hω
    have h1 := internalLength_add_externalLength volume n ω
    rw [← h1] at hω
    obtain ⟨h2, h3⟩ := ENNReal.add_lt_top.1 hω
    rw [← h1, ENNReal.toReal_add h2.ne h3.ne]
  refine ⟨ν, hν, hI, ?_, ?_, ?_⟩
  · have key := tendsto_dist_affine (fun n => inputMeasure volume n) (X := XL)
      (Y := fun (n : ℕ) ω => Real.log n ^ 2 / n * (externalLength volume n ω).toReal -
          Real.log n - Real.log (Real.log n)) measurable_XL
      (fun n => (((hmE n).const_mul _).sub_const _).sub_const _) 1 (fun δ hδ => ?_) hν
      tendsto_charFun_XL
    · simpa only [one_mul] using key
    · refine (hI δ hδ).congr' ?_
      filter_upwards [hadd] with n hn
      refine measure_congr ?_
      filter_upwards [hn] with ω hω
      have h4 : Real.log n ^ 2 / n * (externalLength volume n ω).toReal - Real.log n -
          Real.log (Real.log n) - 1 * XL n ω - -1 =
            -(cs n * (internalLength volume n ω).toReal - 1) := by
        rw [XL, hω]
        unfold cs
        ring
      rw [h4, abs_neg]
  · intro ε hε
    have h1 := mutation_close μ (half_pos hε) Prod.fst measurable_fst
      (fun n => internalLength volume n) (measurable_internalLength volume)
      (fun n ω => by rw [← internalLength_add_externalLength]; exact le_self_add)
      (fun n ω => by
        rw [mutationKernel, Kernel.prod_apply, Measure.map_fst_prod]
        simp [poissonMeasureKernel_apply])
    have hδ : 0 < ε / (2 * (μ + 1)) := by positivity
    have h2 := (hI _ hδ).congr fun n => (mutation_fst n μ (S := {ω | ε / (2 * (μ + 1)) ≤
      |cs n * (internalLength volume n ω).toReal - 1|}) (measurableSet_le measurable_const (by
        have := hmI n
        fun_prop))).symm
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => zero_le)
      fun n => ?_
    refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hp
    obtain ⟨h4, h5⟩ := hcon
    have h6 : Real.log n ^ 2 / n * (p.2.1 : ℝ) - μ =
        (cs n * (p.2.1 : ℝ) - cs n * (μ * (internalLength volume n p.1).toReal)) +
          μ * (cs n * (internalLength volume n p.1).toReal - 1) := by
      unfold cs
      ring
    rw [h6] at hp
    have h7 := hp.trans (abs_add_le _ _)
    rw [abs_mul, NNReal.abs_eq] at h7
    have h8 : (μ : ℝ) * |cs n * (internalLength volume n p.1).toReal - 1| ≤ ε / 2 := by
      calc _ ≤ (μ : ℝ) * (ε / (2 * (μ + 1))) := by gcongr
        _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [μ.coe_nonneg]
    linarith
  · refine tendsto_dist_affine (fun n => mutationMeasure volume n μ) (X := fun n p => XL n p.1)
      (fun n => (measurable_XL n).comp measurable_fst) (fun n => ?_) μ (fun δ hδ => ?_) hν
      fun t => ?_
    · have : Measurable fun p : (Steps n) × (ℕ × ℕ) => (p.2.2 : ℝ) :=
        measurable_from_nat.comp (measurable_snd.comp measurable_snd)
      fun_prop
    · have h1 := mutation_close μ (half_pos hδ) Prod.snd measurable_snd
        (fun n => externalLength volume n) (measurable_externalLength volume)
        (fun n ω => by rw [← internalLength_add_externalLength]; exact le_add_self)
        (fun n ω => by
          rw [mutationKernel, Kernel.prod_apply, Measure.map_snd_prod]
          simp [poissonMeasureKernel_apply])
      have hδ' : 0 < δ / (2 * (μ + 1)) := by positivity
      have h2 := (hI _ hδ').congr fun n => (mutation_fst n μ (S := {ω | δ / (2 * (μ + 1)) ≤
        |cs n * (internalLength volume n ω).toReal - 1|}) (measurableSet_le measurable_const (by
          have := hmI n
          fun_prop))).symm
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        (Eventually.of_forall fun n => zero_le) ?_
      filter_upwards [hadd] with n hn
      have hn' : ∀ᵐ p ∂mutationMeasure volume n μ, (totalLength volume n p.1).toReal =
          (internalLength volume n p.1).toReal + (externalLength volume n p.1).toReal := by
        have hS : MeasurableSet {ω : Steps n | ¬ (totalLength volume n ω).toReal =
            (internalLength volume n ω).toReal + (externalLength volume n ω).toReal} :=
          (measurableSet_eq_fun (measurable_totalLength volume n).ennreal_toReal
            ((hmI n).add (hmE n))).compl
        rw [ae_iff]
        exact (mutation_fst n μ hS).trans (ae_iff.1 hn)
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [hn'] with p hp hq
      by_contra hcon
      have h4 : ¬ δ / 2 ≤
          |cs n * (p.2.2 : ℝ) - cs n * (μ * (externalLength volume n p.1).toReal)| :=
        fun h => hcon (Or.inl h)
      have h5 : ¬ δ / (2 * (μ + 1)) ≤ |cs n * (internalLength volume n p.1).toReal - 1| :=
        fun h => hcon (Or.inr h)
      rw [not_le] at h4 h5
      have hq' : δ ≤ |Real.log n ^ 2 / n * (p.2.2 : ℝ) - μ * Real.log n -
        μ * Real.log (Real.log n) - μ * XL n p.1 - -μ| := hq
      have h6 : Real.log n ^ 2 / n * (p.2.2 : ℝ) - μ * Real.log n -
          μ * Real.log (Real.log n) - μ * XL n p.1 - -μ =
          (cs n * (p.2.2 : ℝ) - cs n * (μ * (externalLength volume n p.1).toReal)) -
            μ * (cs n * (internalLength volume n p.1).toReal - 1) := by
        rw [XL, hp]
        unfold cs
        ring
      rw [h6] at hq'
      have h7 := hq'.trans (abs_sub _ _)
      rw [abs_mul, NNReal.abs_eq] at h7
      have h8 : (μ : ℝ) * |cs n * (internalLength volume n p.1).toReal - 1| ≤ δ / 2 := by
        calc _ ≤ (μ : ℝ) * (δ / (2 * (μ + 1))) := by gcongr
          _ ≤ δ / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [μ.coe_nonneg]
      linarith
    · refine (tendsto_charFun_XL t).congr fun n => ?_
      have h1 := Measure.fst_compProd (inputMeasure volume n) (mutationKernel volume n μ)
      rw [← h1, Measure.fst, Measure.map_map (measurable_XL n) measurable_fst]
      rfl

end WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsWanted
