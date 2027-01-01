/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Lévy's maximal inequality

Let `X 0, X 1, …` be independent real random variables, each symmetric (`X i` and `-X i` have the
same law), and let `S k = ∑ i ∈ Finset.range k, X i`. Lévy's maximal inequality compares the
maximum of the partial sums with the last one: for every `n` and every real `t`, the probability
that `t ≤ S k` for some `k ≤ n` is at most twice the probability that `t ≤ S n`, and the same holds
with absolute values. No moment condition is needed.

## Main results

* `ProbabilityTheory.measure_exists_sum_range_ge_le_two_mul`: both forms.

## Implementation notes

Decompose the event by the first `k` with `t ≤ S k`. This first-passage event depends only on
`X 0, …, X (k - 1)`, and the increment `S n - S k` only on `X k, …, X (n - 1)`, so they are
independent (`ProbabilityTheory.indep_iSup_of_disjoint`). The increment is a sum of independent
symmetric variables, hence symmetric: the joint law of two independent variables is the product
of their laws, so it is unchanged when both are negated. So the increment is nonnegative with
probability at least `1/2`, and on the first-passage event a nonnegative increment gives
`t ≤ S n`. The two-sided form applies the one-sided one to `X` and to `-X`.

## References

* P. Lévy, *Théorie de l'addition des variables aléatoires*, Gauthier-Villars, 1937 (not read;
  unverified), as background.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

-- A finite sum of independent symmetric variables is symmetric.
private theorem identDistrib_neg_finsetSum (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (s : Finset ℕ) :
    IdentDistrib (fun ω => ∑ i ∈ s, X i ω) (fun ω => -∑ i ∈ s, X i ω) μ μ := by
  induction s using Finset.induction_on with
  | empty => simpa using IdentDistrib.refl (μ := μ) (aemeasurable_const (b := (0 : ℝ)))
  | insert a s ha ih =>
    have hU : Measurable fun ω => ∑ i ∈ s, X i ω := Finset.measurable_sum s fun i _ => hX i
    have hU' : Measurable fun ω => -∑ i ∈ s, X i ω := hU.neg
    have hXa' : Measurable fun ω => -X a ω := (hX a).neg
    have hindep : IndepFun (fun ω => ∑ i ∈ s, X i ω) (X a) μ := by
      have h := hind.indepFun_finsetSum_of_notMem hX ha
      rwa [Finset.sum_fn] at h
    have hneg : IndepFun (fun ω => -∑ i ∈ s, X i ω) (fun ω => -X a ω) μ :=
      hindep.comp measurable_neg measurable_neg
    -- the joint laws of the pair and of the negated pair coincide
    have hpair : IdentDistrib (fun ω => (∑ i ∈ s, X i ω, X a ω))
        (fun ω => (-∑ i ∈ s, X i ω, -X a ω)) μ μ := by
      refine ⟨(hU.prodMk (hX a)).aemeasurable, (hU'.prodMk hXa').aemeasurable, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable (hX a).aemeasurable).1 hindep,
        (indepFun_iff_map_prod_eq_prod_map_map hU'.aemeasurable hXa'.aemeasurable).1 hneg,
        ih.map_eq, (hsym a).map_eq]
    have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    convert hpair.comp hadd using 1 <;> funext ω <;>
      simp only [Finset.sum_insert ha, Function.comp_apply] <;> ring

omit [IsProbabilityMeasure μ] in
-- Events determined by `X 0, …, X (k - 1)` and by `X k, X (k + 1), …` are independent.
private theorem measure_inter_eq_mul_of_disjoint (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (k : ℕ) {E D : Set Ω}
    (hE : MeasurableSet[⨆ i ∈ {i | i < k}, MeasurableSpace.comap (X i) inferInstance] E)
    (hD : MeasurableSet[⨆ i ∈ {i | k ≤ i}, MeasurableSpace.comap (X i) inferInstance] D) :
    μ (E ∩ D) = μ E * μ D := by
  have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (X i) inferInstance)
    (fun i => (hX i).comap_le) ((iIndepFun_iff_iIndep _ X μ).1 hind)
    (S := {i | i < k}) (T := {i | k ≤ i})
    (Set.disjoint_left.2 fun i (hi : i < k) (hi' : k ≤ i) => absurd hi' (not_le.2 hi))
  exact (Indep_iff _ _ μ).1 h E D hE hD

-- A finite sum of the `X i`, `i ∈ s`, is measurable for the σ-algebra they generate.
private theorem measurable_sum_iSup (S : Set ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i ∈ S) :
    Measurable[⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance]
      (fun ω => ∑ i ∈ s, X i ω) :=
  Finset.measurable_sum s fun i hi => measurable_iff_comap_le.2
    (le_iSup₂ (f := fun i (_ : i ∈ S) => MeasurableSpace.comap (X i) inferInstance) i (hs i hi))

-- The one-sided inequality, in `ℝ≥0∞`.
private theorem measure_exists_le_le_two_mul (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) (t : ℝ) :
    μ {ω | ∃ k ≤ n, t ≤ ∑ i ∈ range k, X i ω} ≤ 2 * μ {ω | t ≤ ∑ i ∈ range n, X i ω} := by
  -- first passage above `t` at time `k`, and a nonnegative increment from `k` to `n`
  set E : ℕ → Set Ω := fun k => (fun ω => ∑ i ∈ range k, X i ω) ⁻¹' Set.Ici t ∩
    ⋂ j ∈ range k, (fun ω => ∑ i ∈ range j, X i ω) ⁻¹' Set.Iio t with hE
  set D : ℕ → Set Ω := fun k => (fun ω => ∑ i ∈ Ico k n, X i ω) ⁻¹' Set.Ici 0 with hD
  have hS : ∀ s : Finset ℕ, Measurable fun ω => ∑ i ∈ s, X i ω :=
    fun s => Finset.measurable_sum s fun i _ => hX i
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    (hS _ measurableSet_Ici).inter
      (Finset.measurableSet_biInter _ fun j _ => hS _ measurableSet_Iio)
  have hDm : ∀ k, MeasurableSet (D k) := fun k => hS _ measurableSet_Ici
  have hcover : {ω | ∃ k ≤ n, t ≤ ∑ i ∈ range k, X i ω} ⊆ ⋃ k ∈ range (n + 1), E k := by
    classical
    rintro ω ⟨k, hk, hkt⟩
    have hex : ∃ j, t ≤ ∑ i ∈ range j, X i ω := ⟨k, hkt⟩
    simp only [Set.mem_iUnion, mem_range]
    refine ⟨Nat.find hex, Nat.lt_succ_of_le ((Nat.find_min' hex hkt).trans hk),
      Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iInter, mem_range, Set.mem_preimage, Set.mem_Iio]
    exact fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have hdisj : Set.PairwiseDisjoint ↑(range (n + 1)) fun k => E k ∩ D k := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨⟨hk, hk'⟩, -⟩ ⟨⟨hl, hl'⟩, -⟩
    simp only [Set.mem_iInter, mem_range, Set.mem_preimage, Set.mem_Iio, Set.mem_Ici]
      at hk hk' hl hl'
    rcases lt_or_gt_of_ne hkl with h | h
    · exact absurd hk (not_le.2 (hl' k h))
    · exact absurd hl (not_le.2 (hk' l h))
  have hend : ⋃ k ∈ range (n + 1), (E k ∩ D k) ⊆ {ω | t ≤ ∑ i ∈ range n, X i ω} := by
    simp only [Set.iUnion_subset_iff]
    rintro k hk ω ⟨⟨h1, -⟩, h2⟩
    have h1' : t ≤ ∑ i ∈ range k, X i ω := h1
    have h2' : 0 ≤ ∑ i ∈ Ico k n, X i ω := h2
    have := Finset.sum_range_add_sum_Ico (fun i => X i ω) (Nat.lt_succ_iff.1 (mem_range.1 hk))
    change t ≤ ∑ i ∈ range n, X i ω
    linarith
  have hhalf : ∀ k ≤ n, μ (E k) ≤ 2 * μ (E k ∩ D k) := by
    intro k hk
    have hmul : μ (E k ∩ D k) = μ (E k) * μ (D k) := by
      refine measure_inter_eq_mul_of_disjoint hX hind k ?_ ?_
      · refine (measurable_sum_iSup _ _ fun i hi => mem_range.1 hi) measurableSet_Ici |>.inter
          (Finset.measurableSet_biInter _ fun j hj => (measurable_sum_iSup _ _ fun i hi =>
            (mem_range.1 hi).trans (mem_range.1 hj)) measurableSet_Iio)
      · exact (measurable_sum_iSup _ _ fun i hi => (mem_Ico.1 hi).1) measurableSet_Ici
    -- the increment is symmetric, so it is nonnegative with probability at least `1/2`
    have hD2 : 1 ≤ 2 * μ (D k) := by
      have heq : μ (D k) = μ {ω | 0 ≤ -∑ i ∈ Ico k n, X i ω} :=
        (identDistrib_neg_finsetSum hX hind hsym (Ico k n)).measure_mem_eq measurableSet_Ici
      have hc : μ (D k)ᶜ ≤ μ (D k) := by
        rw [heq]
        refine measure_mono fun ω hω => ?_
        simp only [hD, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le] at hω
        change 0 ≤ -∑ i ∈ Ico k n, X i ω
        linarith
      calc (1 : ENNReal) = μ (D k) + μ (D k)ᶜ := by
            rw [measure_add_measure_compl (hDm k), measure_univ]
        _ ≤ μ (D k) + μ (D k) := by gcongr
        _ = 2 * μ (D k) := (two_mul _).symm
    calc μ (E k) = μ (E k) * 1 := (mul_one _).symm
      _ ≤ μ (E k) * (2 * μ (D k)) := by gcongr
      _ = 2 * μ (E k ∩ D k) := by rw [hmul]; ring
  calc μ {ω | ∃ k ≤ n, t ≤ ∑ i ∈ range k, X i ω} ≤ μ (⋃ k ∈ range (n + 1), E k) :=
        measure_mono hcover
    _ ≤ ∑ k ∈ range (n + 1), μ (E k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ range (n + 1), 2 * μ (E k ∩ D k) :=
        sum_le_sum fun k hk => hhalf k (Nat.lt_succ_iff.1 (mem_range.1 hk))
    _ = 2 * μ (⋃ k ∈ range (n + 1), (E k ∩ D k)) := by
        rw [← mul_sum, measure_biUnion_finset hdisj fun k _ => (hEm k).inter (hDm k)]
    _ ≤ 2 * μ {ω | t ≤ ∑ i ∈ range n, X i ω} := by gcongr

-- The two-sided inequality, in `ℝ≥0∞`.
private theorem measure_exists_le_abs_le_two_mul (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ)
    (t : ℝ) :
    μ {ω | ∃ k ≤ n, t ≤ |∑ i ∈ range k, X i ω|} ≤ 2 * μ {ω | t ≤ |∑ i ∈ range n, X i ω|} := by
  rcases le_or_gt t 0 with ht | ht
  · have huniv : {ω | t ≤ |∑ i ∈ range n, X i ω|} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ht.trans (abs_nonneg _)
    rw [huniv, measure_univ, mul_one]
    exact prob_le_one.trans (by norm_num)
  have hind' : iIndepFun (fun i ω => -X i ω) μ :=
    hind.comp (fun _ => Neg.neg) fun _ => measurable_neg
  have hsym' : ∀ i, IdentDistrib (fun ω => -X i ω) (fun ω => -(-X i ω)) μ μ := fun i => by
    simpa using (hsym i).symm
  have h1 := measure_exists_le_le_two_mul hX hind hsym n t
  have h2 : μ {ω | ∃ k ≤ n, t ≤ -∑ i ∈ range k, X i ω} ≤
      2 * μ {ω | t ≤ -∑ i ∈ range n, X i ω} := by
    simpa only [Finset.sum_neg_distrib] using measure_exists_le_le_two_mul
      (X := fun i ω => -X i ω) (fun i => (hX i).neg) hind' hsym' n t
  have hm : ∀ s : Finset ℕ, Measurable fun ω => ∑ i ∈ s, X i ω :=
    fun s => Finset.measurable_sum s fun i _ => hX i
  calc μ {ω | ∃ k ≤ n, t ≤ |∑ i ∈ range k, X i ω|}
      ≤ μ ({ω | ∃ k ≤ n, t ≤ ∑ i ∈ range k, X i ω} ∪
          {ω | ∃ k ≤ n, t ≤ -∑ i ∈ range k, X i ω}) := by
        refine measure_mono fun ω ⟨k, hk, h⟩ => ?_
        rcases le_abs.1 h with h | h
        · exact Or.inl ⟨k, hk, h⟩
        · exact Or.inr ⟨k, hk, h⟩
    _ ≤ μ {ω | ∃ k ≤ n, t ≤ ∑ i ∈ range k, X i ω} +
          μ {ω | ∃ k ≤ n, t ≤ -∑ i ∈ range k, X i ω} := measure_union_le _ _
    _ ≤ 2 * μ {ω | t ≤ ∑ i ∈ range n, X i ω} + 2 * μ {ω | t ≤ -∑ i ∈ range n, X i ω} :=
        add_le_add h1 h2
    _ = 2 * μ ({ω | t ≤ ∑ i ∈ range n, X i ω} ∪ {ω | t ≤ -∑ i ∈ range n, X i ω}) := by
        have hB : MeasurableSet {ω | t ≤ -∑ i ∈ range n, X i ω} :=
          measurableSet_le measurable_const (hm _).neg
        have hAB : Disjoint {ω | t ≤ ∑ i ∈ range n, X i ω} {ω | t ≤ -∑ i ∈ range n, X i ω} :=
          Set.disjoint_left.2 fun ω h h' => by
            simp only [Set.mem_ofPred_eq] at h h'
            linarith
        rw [measure_union hAB hB, mul_add]
    _ = 2 * μ {ω | t ≤ |∑ i ∈ range n, X i ω|} := by
        congr 2
        ext ω
        simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs]

/-- **Lévy's maximal inequality.** Let $X_1, X_2, \dots$ be independent real random variables on a
probability space, each symmetric: $X_i$ and $-X_i$ have the same law. Let $S_0 = 0$ and
$S_k = X_1 + \dots + X_k$. Then for every $n \ge 0$ and every real $t$:

1. the probability that $S_k \ge t$ for some $k \le n$ is at most $2\,\mathbb{P}(S_n \ge t)$;
2. the probability that $|S_k| \ge t$ for some $k \le n$ is at most $2\,\mathbb{P}(|S_n| \ge t)$.

No moment condition is needed. In the formal statement the variables are indexed from $0$, and
$S_k$ is the sum of the first $k$ of them.

Source: derived here. Background: P. Lévy, *Théorie de l'addition des variables aléatoires*,
Gauthier-Villars, 1937 (not read; unverified). -/
theorem measure_exists_sum_range_ge_le_two_mul (hmeas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (h_symm : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ)
    (t : ℝ) :
    μ.real {ω | ∃ k ≤ n, t ≤ ∑ i ∈ range k, X i ω} ≤
        2 * μ.real {ω | t ≤ ∑ i ∈ range n, X i ω} ∧
      μ.real {ω | ∃ k ≤ n, t ≤ |∑ i ∈ range k, X i ω|} ≤
        2 * μ.real {ω | t ≤ |∑ i ∈ range n, X i ω|} := by
  have key : ∀ {A B : Set Ω}, μ A ≤ 2 * μ B → μ.real A ≤ 2 * μ.real B := by
    intro A B h
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top μ B)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
    exact this
  exact ⟨key (measure_exists_le_le_two_mul hmeas h_indep h_symm n t),
    key (measure_exists_le_abs_le_two_mul hmeas h_indep h_symm n t)⟩

end ProbabilityTheory
