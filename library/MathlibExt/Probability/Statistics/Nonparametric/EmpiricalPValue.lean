/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness
public import MathlibExt.Probability.Statistics.SplitConformalExactCoverage
public import MathlibExt.Probability.Statistics.MultipleTesting.MonteCarloPermutationPValue

/-!
# Empirical p-values against i.i.d. null scores

For an observed score `t` and null scores `d : ι → ℝ` indexed by a finite type, the empirical
p-value is `empiricalPValue t d = (1 + #{h | t ≤ d h}) / (|ι| + 1)`, where larger scores are
stronger evidence against the null hypothesis. This file proves that, when the observed score and
the null scores are i.i.d. with a law that has no atoms, the empirical p-value `p` against `n`
null scores satisfies `|P(p ≤ u) - u| ≤ 2 / n` for every `u ∈ [0, 1]`, even if one of the null
scores is replaced by an arbitrary random variable.

## Main definitions

* `empiricalPValue t d`: the empirical p-value `(1 + #{h | t ≤ d h}) / (|ι| + 1)`.

## Main results

* `measure_rankCount_lt_eq`: let `X 0, …, X (n - 1)` be independent real random variables under a
  probability measure, each with law `ν`, where `ν` is a probability measure with no atoms. Then
  for every coordinate `i` and every `k ≤ n`, the strict rank count
  `rankCount (X · ω) i = #{j | X j ω < X i ω}` is less than `k` with probability `k / n`.
* `abs_measureReal_empiricalPValue_le_sub_le`: let `T` be a real random variable,
  `D 0, …, D (n - 1)` real random variables and `g` an index, and suppose that the family
  obtained from `D` by replacing `D g` with `T` is independent under a probability measure `μ`,
  each member with law `ν`, where `ν` is a probability measure with no atoms. No assumption is
  made on `D g`. Then for every `u ∈ [0, 1]` the empirical p-value `p = empiricalPValue T D`
  satisfies `|μ(p ≤ u) - u| ≤ 2 / n`.
* `abs_measureReal_empiricalPValue_neg_le_sub_le`: under the same hypotheses, the lower-tail
  p-value `(1 + #{h | D h ≤ T}) / (n + 1)`, written `empiricalPValue (-T) (-D)`, satisfies the
  same bound.

The proof writes the count `#{h | T ≤ D h}` as `n - 1 - L + b`, where `L` is the strict rank
count of `T` in the family with `D g` replaced by `T`, and `b ∈ {0, 1}` records whether
`T ≤ D g`. By `measure_rankCount_lt_eq`, `L` is uniform on `{0, …, n - 1}`.

## References

* B. Phipson and G. K. Smyth, *Permutation p-values should never be zero: calculating exact
  p-values when permutations are randomly drawn*, Stat. Appl. Genet. Mol. Biol. 9 (2010),
  Article 39; arXiv:1603.05766, Sections 2 and 4.
* C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem
  mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat.
  19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1 and its proof in
  Section S8.1 of the Supplement.
-/

@[expose] public section

open MeasureTheory Finset
open MathlibExt.Probability.Statistics.SplitConformalExactCoverage

namespace ProbabilityTheory

/-- **Empirical p-value against null scores.** For an observed score `t` and null scores
`d : ι → ℝ` indexed by a finite type `ι`,
`empiricalPValue t d = (1 + #{h | t ≤ d h}) / (|ι| + 1)`: one plus the number of null scores at
least `t`, divided by one plus the number of null scores. The Monte Carlo permutation p-value
is the case `d b = T (g b • ω)` (`monteCarloPermutationPValue_eq_empiricalPValue`).

Source: B. Phipson and G. K. Smyth, *Permutation p-values should never be zero: calculating exact
p-values when permutations are randomly drawn*, Stat. Appl. Genet. Mol. Biol. 9 (2010), Article
39; arXiv:1603.05766, Section 4, the exact Monte Carlo p-value `(b + 1) / (m + 1)`, where `b` is
the number of the `m` simulated statistics greater than or equal to the observed one
(Section 2). -/
noncomputable def empiricalPValue {ι : Type*} [Fintype ι] (t : ℝ) (d : ι → ℝ) : ℝ :=
  (1 + ((univ.filter fun h => t ≤ d h).card : ℝ)) / (Fintype.card ι + 1)

/-- **Monte Carlo permutation p-values are empirical p-values.** For a statistic `T`, data `ω`
and drawn group elements `g 0, …, g (B - 1)`, the Monte Carlo permutation p-value
`monteCarloPermutationPValue T ω g` is the empirical p-value of the observed statistic `T ω`
against the null scores `T (g b • ω)`.

Source: B. Phipson and G. K. Smyth, *Permutation p-values should never be zero: calculating exact
p-values when permutations are randomly drawn*, Stat. Appl. Genet. Mol. Biol. 9 (2010), Article
39; arXiv:1603.05766, Section 4. -/
theorem monteCarloPermutationPValue_eq_empiricalPValue {Ω G : Type*}
    [Group G] [MulAction G Ω] {B : ℕ} (T : Ω → ℝ) (ω : Ω) (g : Fin B → G) :
    MathlibExt.Probability.Statistics.MultipleTesting.monteCarloPermutationPValue T ω g =
      empiricalPValue (T ω) fun b => T (g b • ω) := by
  simp [MathlibExt.Probability.Statistics.MultipleTesting.monteCarloPermutationPValue,
    empiricalPValue]

private theorem rankCount_comp_perm' {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : rankCount (fun j => x (σ j)) i = rankCount x (σ i) := by
  unfold rankCount
  refine Finset.card_bij (fun j _ => σ j) (fun j hj => by simpa using hj)
    (fun _ _ _ _ h => σ.injective h) (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)

private theorem measurable_rankCount {n : ℕ} (i : Fin n) :
    Measurable fun x : Fin n → ℝ => rankCount x i := by
  have h : (fun x : Fin n → ℝ => rankCount x i) =
      fun x => ∑ j : Fin n, if x j < x i then 1 else 0 := by
    funext x
    rw [rankCount, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)) measurable_const
    measurable_const

/-- **Uniform strict rank count of an i.i.d. continuous sample.** Let `X 0, …, X (n - 1)` be
independent real random variables under a measure `μ`, each with law `ν`, where `ν` has no atoms
(`ν {x} = 0` for every `x`). Then for every coordinate `i`
and every natural number `k ≤ n`, the strict rank count `rankCount (X · ω) i`, the number of
coordinates `j` with `X j ω < X i ω`, is less than `k` with probability `k / n`. So the strict
rank count is uniform on `{0, …, n - 1}`.

Independence makes `μ` a probability measure, and then the law of each variable makes `ν` one; the
source assumes both, and this is derived here.

Source: B. Phipson and G. K. Smyth, *Permutation p-values should never be zero: calculating exact
p-values when permutations are randomly drawn*, Stat. Appl. Genet. Mol. Biol. 9 (2010), Article
39; arXiv:1603.05766, Section 2 (for a continuous statistic, the number of `m` null statistics
at least the observed one is uniform on `{0, …, m}`) and Section 4. -/
theorem measure_rankCount_lt_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X μ)
    (ν : Measure ℝ) (hlaw : ∀ i, HasLaw (X i) ν μ)
    (hAtom : ∀ x, ν {x} = 0) (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    μ {ω | rankCount (fun j => X j ω) i < k} = k / n := by
  classical
  -- Independence makes `μ` a probability measure, and then `X i` makes `ν` one.
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hlaw i).isProbabilityMeasure_iff.mp inferInstance
  cases n with
  | zero => exact i.elim0
  | succ m =>
  set π : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => ν with hπ
  have hlawX : HasLaw (fun ω j => X j ω) π μ := hIndep.hasLaw_pi hlaw
  set A : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun i => {x | rankCount x i < k} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    measurable_rankCount i (measurableSet_Iio : MeasurableSet (Set.Iio k))
  have hμA : ∀ i, μ {ω | rankCount (fun j => X j ω) i < k} = π (A i) := by
    intro i
    rw [← hlawX.map_eq, Measure.map_apply_of_aemeasurable hlawX.aemeasurable (hAm i)]
    rfl
  have hsame : ∀ i j, π (A i) = π (A j) := by
    intro i j
    have hlawY : HasLaw (fun ω l => X (Equiv.swap i j l) ω) π μ :=
      ((iIndepFun_precomp_of_bijective (Equiv.swap i j).bijective).mpr hIndep).hasLaw_pi
        fun l => hlaw _
    calc π (A i) = μ.map (fun ω l => X (Equiv.swap i j l) ω) (A i) := by rw [hlawY.map_eq]
      _ = μ {ω | rankCount (fun l => X (Equiv.swap i j l) ω) i < k} := by
          rw [Measure.map_apply_of_aemeasurable hlawY.aemeasurable (hAm i)]
          rfl
      _ = μ {ω | rankCount (fun l => X l ω) j < k} := by
          congr 1
          ext ω
          have h := rankCount_comp_perm' (fun l => X l ω) (Equiv.swap i j) i
          simp only [Equiv.swap_apply_left] at h
          simp only [Set.mem_ofPred_eq, h]
      _ = π (A j) := hμA j
  have hinj : ∀ᵐ x ∂π, Function.Injective x := by
    have h := ae_injective_of_nonatomic hIndep ν hlaw hAtom
    rw [← hlawX.map_eq]
    exact (ae_map_iff hlawX.aemeasurable measurableSet_setOf_injective).2 h
  have hsum : ∑ j, π (A j) = k := by
    have hpt : ∀ᵐ x ∂π, ∑ j, (A j).indicator (fun _ => (1 : ENNReal)) x = k := by
      filter_upwards [hinj] with x hx
      rw [← card_filter_rankCount_lt_of_injective hx (k := k) (by simpa using hk),
        Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : rankCount x j < k <;> simp [A, h, Set.indicator]
    calc ∑ j, π (A j) = ∫⁻ x, ∑ j, (A j).indicator (fun _ => (1 : ENNReal)) x ∂π := by
          rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hAm j)]
          simp_rw [lintegral_indicator_const (hAm _), one_mul]
      _ = ∫⁻ _, (k : ENNReal) ∂π := lintegral_congr_ae hpt
      _ = k := by simp
  have hsum' : ∑ j, π (A j) = ((m + 1 : ℕ) : ENNReal) * π (A i) := by
    rw [Finset.sum_congr rfl fun j _ => hsame j i]
    simp
  rw [hμA i, ENNReal.eq_div_iff (by exact_mod_cast Nat.succ_ne_zero m)
    (ENNReal.natCast_ne_top _), ← hsum', hsum]

private theorem card_add_rankCount_update {n : ℕ} (t : ℝ) (d : Fin n → ℝ) (g : Fin n) :
    (univ.filter fun h => t ≤ d h).card + rankCount (Function.update d g t) g + 1 =
      n + if t ≤ d g then 1 else 0 := by
  classical
  have key : (univ.filter fun h => t ≤ d h).card + rankCount (Function.update d g t) g =
      ∑ h, ((if t ≤ d h then 1 else 0) + if Function.update d g t h < t then 1 else 0) := by
    rw [Finset.sum_add_distrib, rankCount, Finset.card_filter, Finset.card_filter]
    simp
  have hrest : ∀ h ∈ univ.erase g,
      ((if t ≤ d h then 1 else 0) + if Function.update d g t h < t then 1 else 0) = 1 := by
    intro h hh
    have hne : h ≠ g := Finset.ne_of_mem_erase hh
    rw [Function.update_of_ne hne]
    by_cases hth : t ≤ d h
    · simp [hth, not_lt.2 hth]
    · simp [hth, lt_of_not_ge hth]
  rw [key, ← Finset.add_sum_erase _ _ (Finset.mem_univ g), Finset.sum_congr rfl hrest,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Function.update_self]
  have hn : 0 < n := g.pos
  by_cases htd : t ≤ d g <;> simp [htd] <;> omega

/-- **Empirical p-value with one dependent null score.** Let `T` be a real random variable,
`D 0, …, D (n - 1)` real random variables and `g` an index, so `n ≥ 1`. Suppose that the family
`Function.update D g T`, obtained from `D` by replacing `D g` with `T`, is independent under a
measure `μ`, each member with law `ν`, where `ν` has no atoms (`ν {x} = 0` for every `x`). No
assumption is made on `D g`. Then for every `u ∈ [0, 1]`
the empirical p-value `p = empiricalPValue T D = (1 + #{h | T ≤ D h}) / (n + 1)` satisfies
`|μ(p ≤ u) - u| ≤ 2 / n`.

Independence makes `μ` a probability measure, and then the law of each member makes `ν` one; the
source assumes both, and this is derived here.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: the proof of Proposition 3.1
in Section S8.1 of the Supplement, which splits off the term of the null score from the same
spectrum and uses that the remaining scores are i.i.d. with a continuous distribution
function. -/
theorem abs_measureReal_empiricalPValue_le_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {T : Ω → ℝ} {D : Fin n → Ω → ℝ}
    (g : Fin n) (hIndep : iIndepFun (Function.update D g T) μ) (ν : Measure ℝ)
    (hlaw : ∀ i, HasLaw (Function.update D g T i) ν μ)
    (hAtom : ∀ x, ν {x} = 0) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |μ.real {ω | empiricalPValue (T ω) (fun h => D h ω) ≤ u} - u| ≤ 2 / n := by
  -- Independence makes `μ` a probability measure, and then the law of the `g`-th member
  -- makes `ν` one.
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hlaw g).isProbabilityMeasure_iff.mp inferInstance
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast g.pos
  set Y := Function.update D g T with hY
  set L : Ω → ℕ := fun ω => rankCount (fun j => Y j ω) g with hL
  have hvec : AEMeasurable (fun ω j => Y j ω) μ := (hIndep.hasLaw_pi hlaw).aemeasurable
  have hLset : ∀ k : ℕ, {ω | L ω < k} = (fun ω j => Y j ω) ⁻¹' {x | rankCount x g < k} :=
    fun k => rfl
  have hLnm : ∀ k : ℕ, NullMeasurableSet {ω | L ω < k} μ := fun k => by
    rw [hLset]
    exact hvec.nullMeasurable (measurable_rankCount g measurableSet_Iio)
  have hLlaw : ∀ k : ℕ, k ≤ n → μ.real {ω | L ω < k} = k / n := by
    intro k hk
    rw [measureReal_def, measure_rankCount_lt_eq hIndep ν hlaw hAtom g hk, ENNReal.toReal_div]
    simp
  have hcompl : ∀ k : ℕ, μ.real {ω | L ω < k}ᶜ = 1 - μ.real {ω | L ω < k} := fun k => by
    rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub₀ (hLnm k),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  -- the deterministic identity `1 + count = n - L + b`
  have hcount : ∀ ω, (n : ℝ) - L ω ≤ 1 + (univ.filter fun h => T ω ≤ D h ω).card ∧
      1 + ((univ.filter fun h => T ω ≤ D h ω).card : ℝ) ≤ n + 1 - L ω := by
    intro ω
    have hupd : (fun j => Y j ω) = Function.update (fun h => D h ω) g (T ω) := by
      funext j
      by_cases hj : j = g
      · subst hj
        simp [hY]
      · simp [hY, Function.update_of_ne hj]
    have h := card_add_rankCount_update (T ω) (fun h => D h ω) g
    rw [← hupd] at h
    have h' : ((univ.filter fun h => T ω ≤ D h ω).card : ℝ) + L ω + 1 =
        n + if T ω ≤ D g ω then 1 else 0 := by exact_mod_cast h
    by_cases htd : T ω ≤ D g ω
    · simp only [htd, ite_true] at h'
      constructor <;> linarith
    · simp only [htd, ite_false] at h'
      constructor <;> linarith
  have hp : ∀ ω, empiricalPValue (T ω) (fun h => D h ω) =
      (1 + ((univ.filter fun h => T ω ≤ D h ω).card : ℝ)) / (n + 1) := by
    intro ω
    simp [empiricalPValue]
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  rw [abs_le]
  constructor
  · -- lower bound
    set a : ℝ := (n + 1) * (1 - u) with ha
    have ha0 : 0 ≤ a := mul_nonneg hn1.le (by linarith)
    set k := ⌈a⌉₊ with hk
    have hsub : {ω | L ω < k}ᶜ ⊆ {ω | empiricalPValue (T ω) (fun h => D h ω) ≤ u} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hk, Nat.lt_ceil, not_lt] at hω
      simp only [Set.mem_ofPred_eq, hp, div_le_iff₀ hn1]
      have := (hcount ω).2
      nlinarith
    have hmono := measureReal_mono (μ := μ) hsub
    rw [hcompl] at hmono
    by_cases hkn : k ≤ n
    · rw [hLlaw k hkn] at hmono
      have hklt : (k : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
      have : (k : ℝ) / n ≤ (a + 1) / n := div_le_div_of_nonneg_right hklt.le hn.le
      have h2 : 1 - (a + 1) / n - u = -((2 - u) / n) := by
        rw [ha]
        field_simp
        ring
      have h3 : (2 - u) / n ≤ 2 / n := div_le_div_of_nonneg_right (by linarith) hn.le
      linarith
    · have han : (n : ℝ) < a := by
        by_contra hcon
        exact hkn (Nat.ceil_le.2 (not_lt.1 hcon))
      have hu : u * (n + 1) < 1 := by rw [ha] at han; nlinarith
      have h0 : 0 ≤ μ.real {ω | empiricalPValue (T ω) (fun h => D h ω) ≤ u} :=
        measureReal_nonneg
      have h4 : u < 2 / n := by
        rw [lt_div_iff₀ hn]
        nlinarith
      linarith
  · -- upper bound
    set a : ℝ := n - u * (n + 1) with ha
    set k := ⌈a⌉₊ with hk
    have hkn : k ≤ n := Nat.ceil_le.2 (by rw [ha]; nlinarith)
    have hsub : {ω | empiricalPValue (T ω) (fun h => D h ω) ≤ u} ⊆ {ω | L ω < k}ᶜ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hp, div_le_iff₀ hn1] at hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hk, Nat.lt_ceil, not_lt]
      have := (hcount ω).1
      rw [ha]
      nlinarith
    have hmono := measureReal_mono (μ := μ) hsub
    rw [hcompl, hLlaw k hkn] at hmono
    have hak : a ≤ k := Nat.le_ceil a
    have h1 : a / n ≤ (k : ℝ) / n := div_le_div_of_nonneg_right hak hn.le
    have h2 : 1 - a / n - u = u / n := by
      rw [ha]
      field_simp
      ring
    have h3 : u / n ≤ 2 / n := div_le_div_of_nonneg_right (by linarith) hn.le
    linarith

/-- **Lower-tail empirical p-value with one dependent null score.** Under the hypotheses of
`abs_measureReal_empiricalPValue_le_sub_le`: `T` and `D 0, …, D (n - 1)` are real random
variables, `g` is an index, the family `Function.update D g T` is independent under a
measure `μ`, each member with law `ν`, where `ν` has no atoms, and no assumption is made on
`D g`. Then for every `u ∈ [0, 1]` the lower-tail p-value
`empiricalPValue (-T) (-D) = (1 + #{h | D h ≤ T}) / (n + 1)` satisfies `|μ(p ≤ u) - u| ≤ 2 / n`.

Independence makes `μ` a probability measure, and then the law of each member makes `ν` one; the
source assumes both, and this is derived here.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1, whose
p-value is `[1 + ∑_h I{z_g^(T) ≥ z_h^(D)}] / (q + 1)`, and its proof in Section S8.1 of the
Supplement. -/
theorem abs_measureReal_empiricalPValue_neg_le_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {T : Ω → ℝ} {D : Fin n → Ω → ℝ}
    (g : Fin n) (hIndep : iIndepFun (Function.update D g T) μ) (ν : Measure ℝ)
    (hlaw : ∀ i, HasLaw (Function.update D g T i) ν μ)
    (hAtom : ∀ x, ν {x} = 0) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |μ.real {ω | empiricalPValue (-T ω) (fun h => -D h ω) ≤ u} - u| ≤ 2 / n := by
  -- Independence makes `μ` a probability measure, and then the law of the `g`-th member
  -- makes `ν` one.
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hlaw g).isProbabilityMeasure_iff.mp inferInstance
  have hupd : Function.update (fun h ω => -D h ω) g (fun ω => -T ω) =
      fun h ω => -(Function.update D g T h ω) := by
    funext h ω
    by_cases hh : h = g
    · subst hh
      simp
    · simp [Function.update_of_ne hh]
  have hneg : HasLaw (Neg.neg : ℝ → ℝ) (ν.map Neg.neg) ν := ⟨measurable_neg.aemeasurable, rfl⟩
  refine abs_measureReal_empiricalPValue_le_sub_le (T := fun ω => -T ω)
    (D := fun h ω => -D h ω) g ?_ (ν.map Neg.neg) ?_ ?_ hu0 hu1
  · rw [hupd]
    exact hIndep.comp (fun _ x => -x) fun _ => measurable_neg
  · intro i
    rw [hupd]
    exact hneg.comp (hlaw i)
  · intro x
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' {x} = {-x} := by
      ext y
      simp
    rw [Measure.map_apply measurable_neg (measurableSet_singleton x), hpre]
    exact hAtom (-x)

end ProbabilityTheory
