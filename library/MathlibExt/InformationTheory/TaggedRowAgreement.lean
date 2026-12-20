/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonBinomial
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous lists with visible coordinate tags

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3 and Theorem 8.4, pp. 288–289.
The source states nonconstructive existence in terms of a supremum over grid-constrained Bernoulli
means. Here the finite grid, parameter thresholds and simultaneous witnesses are formalized
directly. No untagged equal-mean reduction or efficient table construction is asserted. -/

public section

namespace InformationTheory.TaggedRowAgreement

open Finset MeasureTheory ProbabilityTheory Real

private abbrev Row (D q : ℕ) := Fin D → Fin q
private abbrev Target (D q : ℕ) := Finset (Fin D × Fin q)
private abbrev Profile (D q : ℕ) := Fin D → Fin (q + 1)
private def slice {D q : ℕ} (T : Target D q) (i : Fin D) := univ.filter fun y ↦ (i, y) ∈ T

/-- **Target section profile.**
For each of $D$ tagged positions count accepted letters among $q$ symbols. These integers,
between zero and $q$, determine the Bernoulli parameters after division by $q>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3 and Theorem 8.4, pp. 288–289;
the quantized means are represented here by individual section counts. -/
@[expose] def profile {D q : ℕ} (T : Finset (Fin D × Fin q)) (i : Fin D) : Fin (q + 1) :=
  ⟨(univ.filter (fun y ↦ (i, y) ∈ T)).card, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun y : Fin q ↦ (i, y) ∈ T)))⟩

private lemma total_profile {D q : ℕ} (T : Target D q) : ∑ i, (profile T i).val = T.card := by
  have he : (∑ z : Fin D × Fin q, if z ∈ T then 1 else 0) = T.card := by simp
  rw [← he, Fintype.sum_prod_type]; simp only [profile, card_filter]


private noncomputable abbrev U (q : ℕ) [NeZero q] := (PMF.uniformFintype (Fin q)).toMeasure
private noncomputable abbrev R (D q : ℕ) [NeZero q] := Measure.pi (fun _ : Fin D ↦ U q)
private abbrev hits {D q : ℕ} (T : Target D q) (w : Row D q) := #{i | (i, w i) ∈ T}
private noncomputable abbrev pval {D q : ℕ} (s : Profile D q) (i : Fin D) := (s i).val / (q : ℝ)

/-- **Exact heterogeneous row tail.**
Choose each letter of a row independently and uniformly from $q>0$ symbols. For any tagged
target and integer cutoff $h$, the probability of at least $h$ hits is the Poisson-binomial
tail with the actual section densities, not a binomial tail at their average.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288;
here the Bernoulli parameters and independence are derived for a concrete random row. -/
theorem row_tail (D q h : ℕ) [NeZero q] (T : Finset (Fin D × Fin q)) :
    (Measure.pi (fun _ : Fin D ↦ (PMF.uniformFintype (Fin q)).toMeasure)).real
      {w | h ≤ (univ.filter (fun i ↦ (i, w i) ∈ T)).card} =
      poissonBinomialTail (fun i ↦ (profile T i).val / (q : ℝ)) h := by
  classical
  let E (i : Fin D) : Set (Row D q) := (fun w : Row D q ↦ w i) ⁻¹' (slice T i : Set (Fin q))
  let H (i : Fin D) := (E i).indicator (1 : Row D q → ℕ)
  have hm i : MeasurableSet (E i) := (E i).toFinite.measurableSet
  have hp i : (R D q).real (E i) = pval (profile T) i := by
    rw [measureReal_def, (measurePreserving_eval (fun _ : Fin D ↦ U q) i).measure_preimage
      (slice T i).measurableSet.nullMeasurableSet,
      PMF.toMeasure_uniformFintype_apply _ (slice T i).measurableSet]
    simp [pval, profile, slice, ENNReal.toReal_div]
  have bern i : IsBernoulliRV (H i) (R D q) (pval (profile T) i) := by
    rw [← hp]; exact ⟨⟨measureReal_nonneg, measureReal_le_one⟩,
      hasLaw_indicator_one_bernoulliMeasure (hm i).nullMeasurableSet⟩
  have indep : iIndepFun H (R D q) := by
    let f i := (slice T i : Set (Fin q)).indicator (1 : Fin q → ℕ)
    have eq i w : H i w = f i (w i) := by by_cases h : w i ∈ slice T i <;> simp [H, E, f, h]
    simpa only [show H = fun i w ↦ f i (w i) from funext fun i ↦ funext (eq i)] using
      iIndepFun_pi (μ := fun _ : Fin D ↦ U q) (X := f) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have eq w : ∑ i, H i w = hits T w := by
    unfold hits; rw [card_filter]; apply sum_congr rfl; intro i _
    by_cases h : (i, w i) ∈ T <;> simp [H, E, slice, h]
  change ((R D q) {w | h ≤ hits T w}).toReal = poissonBinomialTail (pval (profile T)) h
  simpa only [eq] using measure_le_sum_eq_poissonBinomialTail bern indep
    (fun i ↦ measurable_const.indicator (hm i)) h

private def profiles (D q t : ℕ) : Finset (Profile D q) := univ.filter fun s ↦ ∑ i, (s i).val ≤ t
private lemma nonempty_profiles (D q t : ℕ) : (profiles D q t).Nonempty := ⟨0, by simp [profiles]⟩

/-- **Finite worst-case tagged tail.**
Among all profiles $0\le s_i\le q$ with $\sum_i s_i\le t$, maximize the actual tail with
success probabilities $s_i/q$. For $D,q>0$ this uses mean at most $t/(Dq)$ on the grid
$1/q$. At full agreement it retains the grid restriction instead of replacing the maximum
by the power of the mean bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288;
the supremum is implemented as an attained finite grid maximum, including the endpoint. -/
noncomputable def worst (D q t h : ℕ) := (profiles D q t).sup' (nonempty_profiles ..)
  (fun s ↦ poissonBinomialTail (pval s) h)

/-- **Every feasible profile is covered.**
For grid counts $s_i$ of total at most $t$, the Poisson-binomial tail at $h$ hits is bounded
by the common worst tail. The comparison need not be sharp for an individual target.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288; here domination by the supremum is proved for the finite grid with spacing $1/q$. -/
theorem profile_le {D q t h : ℕ} (s : Fin D → Fin (q + 1)) (hs : ∑ i, (s i).val ≤ t) :
    poissonBinomialTail (fun i ↦ (s i).val / (q : ℝ)) h ≤ worst D q t h :=
  le_sup' (fun v ↦ poissonBinomialTail (pval (q := q) v) h)
    (show s ∈ profiles D q t from mem_filter.mpr ⟨mem_univ _, hs⟩)

/-- **Full-agreement mass of an individual profile.**
For a fixed grid profile and positive alphabet size $q$, the tail at $D$ hits is the product
of the $D$ section densities. In particular, a zero section rules out full agreement even
when the overall target density is positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3 and discussion after Theorem 8.4, pp. 288–289;
the product for each fixed profile is proved here, without equality in the mean bound. -/
theorem full_profile {D q : ℕ} (s : Fin D → Fin (q + 1)) :
    poissonBinomialTail (fun i ↦ (s i).val / (q : ℝ)) D = ∏ i, (s i).val / (q : ℝ) := by
  have he : (univ : Finset (Fin D)).powersetCard D = {univ} := by
    ext A; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
    constructor
    · intro hh; exact eq_of_subset_of_card_le (subset_univ _) (by simp [hh])
    · rintro rfl; simp
  simp [poissonBinomialTail, poissonBinomialPMF, he]

/-- **Attainment by a tagged target.**
At size budget $t$ the worst grid tail is the actual tail of a target with at most $t$
pairs, for every integer threshold. A profile is realized by taking an initial segment in
each section. No equality of the section probabilities is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288; here a maximizing quantized law is realized by a finite tagged target. -/
theorem attained (D q t h : ℕ) : ∃ T : Finset (Fin D × Fin q), T.card ≤ t ∧
    worst D q t h = poissonBinomialTail (fun i ↦ (profile T i).val / (q : ℝ)) h := by
  obtain ⟨s, hs, hm⟩ := exists_mem_eq_sup' (nonempty_profiles D q t)
    (fun s ↦ poissonBinomialTail (pval s) h)
  let T := univ.filter (fun z : Fin D × Fin q ↦ z.2.val < (s z.1).val)
  have eq : profile T = s := by
    funext i; apply Fin.ext
    simp [profile, T, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ (s i).isLt)]
  exact ⟨T, by rw [← total_profile, eq]; exact (mem_filter.mp hs).2, by rw [eq]; exact hm⟩

/-- **Full agreement bounded by the mean density power.**
For $D>0$, every allowed profile at size budget $t$ gives full-hit probability
at most $(t/(Dq))^D$. Taking the grid maximum preserves this upper bound. Equality is not
assumed when $t/D$ is not an integer; division by zero is zero for a degenerate alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, discussion following Theorem 8.4, p. 289;
the source uses positive alphabet size; the grid bound here also permits $q=0$ by convention. -/
theorem full_bound (D q t : ℕ) [NeZero D] :
    worst D q t D ≤ ((t : ℝ) / (D * q)) ^ D := by
  apply sup'_le; intro s hs
  rw [full_profile]
  let p := pval s
  have hp i : 0 ≤ p i := by dsimp [p, pval]; positivity
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have ha := geom_mean_le_arith_mean univ (fun _ : Fin D ↦ (1 : ℝ)) p
    (fun _ _ ↦ zero_le_one) (by simpa using hd) (fun i _ ↦ hp i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Real.rpow_one,
    one_mul] at ha
  have ht : (∑ i, ((s i).val : ℝ)) ≤ t := by exact_mod_cast (mem_filter.mp hs).2
  have hh : (∑ i, p i) / D ≤ (t : ℝ) / (D * q) := by
    dsimp [p, pval]; rw [← sum_div, div_div, mul_comm (q : ℝ)]
    exact div_le_div_of_nonneg_right ht (by positivity)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ ↦ hp i) _) (ha.trans hh) D
  rwa [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ ↦ hp i) (NeZero.ne D)] at hpow

private noncomputable abbrev tables (N D q : ℕ) [NeZero q] := Measure.pi fun _ : Fin N ↦ R D q
private abbrev event {D q : ℕ} (T : Target D q) (h : ℕ) := {w : Row D q | h ≤ hits T w}
private abbrev listAt {N D q : ℕ} (G : Fin N → Row D q) (T : Target D q) (h : ℕ) :=
  univ.filter fun x ↦ h ≤ hits T (G x)

private lemma witness {N D q : ℕ} [NeZero q] (S : Finset (Fin N)) (T : Target D q) (h : ℕ) :
    (tables N D q).real {G | S ⊆ listAt G T h} ≤ worst D q T.card h ^ S.card := by
  classical
  have ind : iIndepFun (fun i (G : Fin N → Row D q) ↦ G i) (tables N D q) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hs : {G : Fin N → Row D q | S ⊆ listAt G T h} = ⋂ i ∈ S, Function.eval i ⁻¹' event T h := by
    ext G; simp [listAt, subset_iff, Set.mem_iInter, event]
  have hn : 0 ≤ poissonBinomialTail (pval (profile T)) h :=
    (row_tail D q h T) ▸ measureReal_nonneg
  apply le_trans _ (pow_le_pow_left₀ hn (profile_le (profile T) (total_profile T).le) _)
  rw [hs, measureReal_def, ind.measure_inter_preimage_eq_mul S
    (fun _ _ ↦ (event T h).toFinite.measurableSet),
    ENNReal.toReal_prod]
  have he (i : Fin N) : ((tables N D q) (Function.eval i ⁻¹' event T h)).toReal =
      poissonBinomialTail (pval (profile T)) h := by
    rw [(measurePreserving_eval (fun _ : Fin N ↦ R D q) i).measure_preimage
      (event T h).toFinite.measurableSet.nullMeasurableSet]
    exact (row_tail D q h T)
  rw [show ∏ i ∈ S, ((tables N D q) (Function.eval i ⁻¹' event T h)).toReal = _ from
    prod_congr rfl (fun i _ ↦ he i), prod_const]

/-- **Witness cost for a tagged target size.**
For a table with $N$ rows, $D$ coordinates and $q>0$ symbols, charge a choice of $K$ rows,
a choice of $t$ tagged pairs among $Dq$, and the $K$th power of the grid tail at $h$ hits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Theorem 8.4, p. 289; the two subset factors of the theorem are used with the finite grid maximum. -/
@[expose] noncomputable def cost (N D q K t h : ℕ) :=
  (N.choose K : ℝ) * (D * q).choose t * worst D q t h ^ K

private lemma cutoff_exists (N D q K t : ℕ) (hK : 0 < K) {b : ℝ} (hb : 0 ≤ b) :
    ∃ h, cost N D q K t h ≤ b := by
  refine ⟨D + 1, ?_⟩
  have h : worst D q t (D + 1) ≤ 0 := sup'_le _ _ fun s _ ↦ by simp [poissonBinomialTail]
  have hz : worst D q t (D + 1) = 0 := by
    apply le_antisymm h; apply le_trans _ (le_sup' (s := profiles D q t)
      (fun s ↦ poissonBinomialTail (pval s) (D + 1))
      (show (0 : Profile D q) ∈ _ by simp [profiles]))
    simp [poissonBinomialTail]
  simpa only [cost, hz, zero_pow hK.ne', mul_zero] using hb

private lemma block_bound {N D q K t : ℕ} [NeZero q] {b : ℝ} (hK : 0 < K) (hb : 0 ≤ b) :
    (tables N D q).real {G | ∃ (T : Target D q) (h : ℕ), T.card = t ∧
      cost N D q K t h ≤ b ∧ K ≤ (listAt G T h).card} ≤ b := by
  classical
  let ex := cutoff_exists N D q K t hK hb
  let u := Nat.find ex
  let P := (univ : Finset (Fin N)).powersetCard K
  let Q := (univ : Finset (Fin D × Fin q)).powersetCard t
  let bad (z : P × Q) := {G : Fin N → Row D q | z.1.val ⊆ listAt G z.2.val u}
  have sub : {G | ∃ (T : Target D q) (h : ℕ), T.card = t ∧ cost N D q K t h ≤ b ∧
      K ≤ (listAt G T h).card} ⊆ ⋃ z, bad z := by
    rintro G ⟨T, h, hT, hw, hl⟩
    obtain ⟨S, hs, hS⟩ := exists_subset_card_eq hl
    have le : u ≤ h := Nat.find_min' ex hw
    refine Set.mem_iUnion.mpr ⟨(⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩,
      ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩⟩), ?_⟩
    intro x hx; exact mem_filter.mpr ⟨mem_univ _, le.trans (mem_filter.mp (hs hx)).2⟩
  apply (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  have bound (z : P × Q) : (tables N D q).real (bad z) ≤ worst D q t u ^ K := by
    simpa only [(mem_powersetCard.mp z.1.property).2, (mem_powersetCard.mp z.2.property).2, bad]
      using witness (D := D) z.1.val z.2.val u
  apply (sum_le_sum (s := univ) (fun z _ ↦ bound z)).trans
  have ha : cost N D q K t u ≤ b := Nat.find_spec ex
  simpa [P, Q, cost, Fintype.card_prod] using ha

/-- **A single table for a prescribed allocation of failure probabilities.**
With positive alphabet size $q$, assign nonnegative budgets to positive sizes $K\le N$ and
$t\le Dq$, totaling less than one. One table simultaneously has fewer than $K$ qualifying
rows for every nonempty $t$-element target and every integer cutoff whose cost fits the
budget. Only the least affordable cutoff per size pair needs to be protected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Theorem 8.4, p. 289; here arbitrary summable finite allocations replace the theorem's specific weights. -/
theorem allocated (N D q : ℕ) [NeZero q] (b : ℕ → ℕ → ℝ) (hb : ∀ k t, 0 ≤ b k t)
    (hs : ∑ i : Fin N, ∑ j : Fin (D * q), b (i.val + 1) (j.val + 1) < 1) :
    ∃ G : Fin N → Fin D → Fin q, ∀ (T : Finset (Fin D × Fin q)) (K h : ℕ),
      T.Nonempty → 0 < K → cost N D q K T.card h ≤ b K T.card →
      (univ.filter (fun x ↦ h ≤ (univ.filter (fun i ↦ (i, G x i) ∈ T)).card)).card < K := by
  classical
  let F (u : Fin N × Fin (D * q)) := {G : Fin N → Row D q | ∃ (T : Target D q) (h : ℕ),
    T.card = u.2.val + 1 ∧ cost N D q (u.1.val + 1) (u.2.val + 1) h ≤
      b (u.1.val + 1) (u.2.val + 1) ∧
    u.1.val + 1 ≤ (listAt G T h).card}
  have htotal := (measureReal_iUnion_fintype_le (μ := tables N D q) F).trans
    (sum_le_sum (s := univ) (fun u _ ↦ block_bound (N := N) (D := D) (q := q) (t := u.2.val + 1)
      (K := u.1.val + 1) (by omega) (hb _ _)))
  rw [Fintype.sum_prod_type] at htotal
  obtain ⟨G, hG⟩ : ∃ G, G ∉ ⋃ u, F u := by
    by_contra! hh; rw [Set.eq_univ_of_forall hh, probReal_univ] at htotal; linarith
  refine ⟨G,?_⟩; intro T K h ht hk hc; by_contra! hlarge
  have ha : K ≤ N := hlarge.trans (by simpa using card_le_univ (listAt G T h))
  have hT : T.card ≤ D * q := by simpa [Fintype.card_prod] using card_le_univ T
  let i : Fin N := ⟨K - 1, by omega⟩
  let j : Fin (D * q) := ⟨T.card - 1, by have := card_pos.mpr ht; omega⟩
  apply hG; apply Set.mem_iUnion.mpr; refine ⟨(i, j), T, h, ?_⟩
  simpa only [i, j, Nat.sub_add_cancel hk, Nat.sub_add_cancel (card_pos.mpr ht)] using
    And.intro (rfl : T.card = T.card) ⟨hc, hlarge⟩

/-- **Tagged list at a fractional agreement threshold.**
At positive degree, interior thresholds require strictly more than $D\alpha$ hits, while
$\alpha=1$ requires all tagged positions to hit. The integer cutoff is $D$ at the endpoint
and $\lfloor D\alpha\rfloor+1$ elsewhere. Only $0<\alpha\le1$ is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288;
the strict tail and its distinct endpoint convention are encoded by an integer cutoff. -/
@[expose] noncomputable def threshold (D : ℕ) (α : ℝ) : ℕ := if α = 1 then D else ⌊α * D⌋₊ + 1

/-- **Interior ties and the full-hit endpoint.**
For $D>0$, $0<\alpha\le1$ and $j\le D$ hits, the integer cutoff accepts exactly a strict
excess over $\alpha$ in the interior, and exactly $j=D$ at one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288; here the two conventions are proved equivalent to the integer test. -/
theorem threshold_spec {D j : ℕ} (hd : 0 < D) (hj : j ≤ D) {α : ℝ} (ha : α ∈ Set.Ioc 0 1) :
    threshold D α ≤ j ↔ if α = 1 then j = D else α < j / (D : ℝ) := by
  by_cases h : α = 1
  · simp only [threshold, h, ite_true]; omega
  · simp only [threshold, ite_eq_right h, Nat.succ_le_iff,
      Nat.floor_lt (mul_nonneg ha.1.le (Nat.cast_nonneg D)),
      lt_div_iff₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < D)]

private lemma invsq (n : ℕ) : ∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2 < 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / ((i : ℝ) + 1) ^ 2) n]
  suffices h : ∀ a : ℕ, ∑ i ∈ range (a + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((a : ℝ) + 1) by
    cases n with
    | zero => norm_num
    | succ a => exact (h a).trans_lt (by have : 0 < 1 / ((a : ℝ) + 1) := by positivity
                                         linarith)
  intro a; induction a with
  | zero => norm_num
  | succ a ih =>
    rw [sum_range_succ]; push_cast
    apply (add_le_add_left ih _).trans
    field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) a]

/-- **Unified strong tagged agreement theorem.**
For positive $D,q$ one table bounds all targets and $0<\alpha\le1$ simultaneously. For
nonempty $T$, its list has fewer than every positive $K$ satisfying the displayed grid-tail
budget. For $T=\varnothing$ its list is empty. This conditional form implies the weak bound
by the minimum qualifying $K$; it makes no algorithmic claim.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Theorem 8.4, p. 289;
the printed weak minimum-cap bound is obtained here by excluding witnesses of size $K$ itself,
with the empty target handled separately. -/
theorem unified (N D q : ℕ) [NeZero D] [NeZero q] : ∃ G : Fin N → Fin D → Fin q,
    ∀ (T : Finset (Fin D × Fin q)) (α : ℝ), α ∈ Set.Ioc 0 1 →
    let h := threshold D α
    let L := univ.filter (fun x ↦ h ≤ (univ.filter (fun i ↦ (i, G x i) ∈ T)).card)
    (T = ∅ → L = ∅) ∧ (T.Nonempty → ∀ K > 0,
      cost N D q K T.card h ≤ 1 / (4 * (K : ℝ) ^ 2 * (T.card : ℝ) ^ 2) →
      L.card < K) := by
  let w (k t : ℕ) := (1 / (k : ℝ) ^ 2) * (1 / (t : ℝ) ^ 2) / 4
  have hsum : ∑ i : Fin N, ∑ j : Fin (D * q), w (i.val + 1) (j.val + 1) < 1 := by
    simp only [w, Nat.cast_add_one, ← sum_div, ← mul_sum, ← sum_mul]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [mul_lt_mul_of_pos_right (invsq N) (show 0 < (2 : ℝ) by norm_num),
      mul_le_mul_of_nonneg_left (invsq (D * q)).le (show 0 ≤ ∑ i : Fin N, 1 / ((i.val : ℝ) + 1) ^ 2
        from sum_nonneg (by intros; positivity))]
  obtain ⟨G, hg⟩ := allocated N D q w (fun _ _ ↦ by dsimp [w]; positivity) hsum
  refine ⟨G,?_⟩; intro T α _ h L
  refine ⟨?_, fun ht K hk hc ↦ hg T K h ht hk (hc.trans_eq ?_)⟩
  · rintro rfl; have hh : h ≠ 0 := by
      dsimp only [h, threshold]; split_ifs <;> first | exact NeZero.ne D | exact Nat.succ_ne_zero _
    dsimp [L]; simp [hh]
  · dsimp [w]; simp only [mul_inv_rev, div_eq_mul_inv]; ring

end InformationTheory.TaggedRowAgreement
