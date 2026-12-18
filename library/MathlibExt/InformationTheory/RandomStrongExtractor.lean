/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A random strong extractor for every capped source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The source states existence with additive O(1) in the bit lengths;
here a random-table bound gives explicit sufficient finite sizes. -/

public section

namespace InformationTheory.RandomStrongExtractor

open MeasureTheory ProbabilityTheory Finset Real
open MathlibExt.Probability.HoeffdingBounded

private abbrev Table (N D M : ℕ) := Fin N × Fin D → Fin M
private abbrev Test (D M : ℕ) := Finset (Fin D × Fin M)
private abbrev hit {D M : ℕ} (T : Test D M) (d : Fin D) (y : Fin M) : ℝ :=
  if (d, y) ∈ T then 1 else 0

/-- **Joint-event probability in one row.**
For a full function $F$ on input-seed pairs, a joint event $T$ and input $x$, average its
indicator at $(d,F(x,d))$ over the $D>0$ seed values. In particular the accepted set of
symbols is allowed to change with the seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, p. 178; The source retains the seed with the output; here an event in
their product is evaluated as a seed average for each input row. -/
@[expose] noncomputable def row {N D M : ℕ} (F : Fin N × Fin D → Fin M) (T : Finset (Fin D × Fin M))
    (x : Fin N) : ℝ := (∑ d, if (d, F (x, d)) ∈ T then 1 else 0) / D

/-- **Strong extraction tested on the joint alphabet.**
For a table with $N$ inputs, $D>0$ seeds and $M>0$ outputs, take every normalized nonnegative
real source with point masses at most $1/K$, where $K>0$. On every joint event the absolute
mass difference between the extracted pair and the independent uniform pair must be at most
$e$. This event formulation of statistical distance keeps the seed visible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, p. 178; The book tests closeness of a binary seed–output pair; here
arbitrary finite sizes use joint events and the input atom cap 1/K. -/
abbrev Strong {N D M : ℕ} (F : Fin N × Fin D → Fin M) (K : ℕ) (e : ℝ) :=
  ∀ w : Fin N → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ 1 / (K : ℝ)) → ∑ x, w x = 1 →
    ∀ T : Finset (Fin D × Fin M), |∑ x, w x * row F T x - T.card / (D * M : ℝ)| ≤ e

/-- **Distribution on full seeded tables.**
Choose every input-seed entry independently and uniformly from the nonempty output
alphabet. A sample is one deterministic table, later tested on all admissible sources.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The text points to the probabilistic existence proof; here the
full seeded table is modeled by independent uniform entries. -/
noncomputable abbrev randomTable (N D M : ℕ) [NeZero M] : Measure (Fin N × Fin D → Fin M) :=
  Measure.pi fun _ ↦ (PMF.uniformFintype (Fin M)).toMeasure

/-- **Uniform probability of a collection of complete tables.**
For positive output size $M$, the probability of a finite collection of full tables is
its cardinality divided by $M^{ND}$. All $ND$ input-seed entries, including those outside
any particular support, are part of the same random choice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; For the random-table argument suggested there, the exact mass of a
table event is counted here as its size divided by M^(ND). -/
theorem table_count (N D M : ℕ) [NeZero M] (B : Finset (Fin N × Fin D → Fin M)) :
    (randomTable N D M).real (B : Set (Fin N × Fin D → Fin M)) = B.card / (M : ℝ) ^ (N * D) := by
  have unif : randomTable N D M = (PMF.uniformFintype (Fin N × Fin D → Fin M)).toMeasure := by
    apply Measure.ext_of_singleton; intro F
    rw [randomTable, Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, prod_const, card_univ, Fintype.card_fun,
      Nat.cast_pow, ENNReal.inv_pow]
  rw [unif, measureReal_def, PMF.toMeasure_uniformFintype_apply _ B.measurableSet]
  simp [ENNReal.toReal_div, Fintype.card_prod]

private lemma top_set {N K : ℕ} (hk : K ≤ N) (g : Fin N → ℝ) : ∃ S : Finset (Fin N),
    S.card = K ∧ ∀ i ∈ S, ∀ j ∉ S, g j ≤ g i := by
  obtain ⟨S, hS, hm⟩ := exists_max_image (univ.powersetCard K) (fun S ↦ ∑ x ∈ S, g x)
    (powersetCard_nonempty.mpr (by simpa using hk))
  have hc := (mem_powersetCard.mp hS).2
  refine ⟨S, hc,?_⟩; intro i hi j hj
  let R := S.erase i
  have hji : j ∉ R := fun h ↦ hj (mem_of_mem_erase h)
  have hR : (insert j R).card = K := by
    rw [card_insert_of_notMem hji, ← hc]; exact card_erase_add_one hi
  have h := hm (insert j R) (mem_powersetCard.mpr ⟨subset_univ _, hR⟩)
  rw [sum_insert hji, ← sum_erase_add S g hi] at h; dsimp [R] at h; linarith

/-- **Top-support bound for an arbitrary capped source.**
For $1\le K\le N$, among normalized nonnegative weights bounded atomwise by $1/K$, the
expectation of any real score is maximized by putting mass $1/K$ on $K$ largest scores.
The maximizing support does not depend on the source weights. Ties may be settled arbitrarily.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The theorem covers every k-source; here a direct extremal argument
puts mass 1/K on a set of K largest scores, without a flat-source decomposition. -/
theorem capped_max {N K : ℕ} (hK : 0 < K) (hk : K ≤ N) (g : Fin N → ℝ) :
    ∃ S : Finset (Fin N), S.card = K ∧ ∀ w : Fin N → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ 1 / (K : ℝ)) →
      ∑ x, w x = 1 → ∑ x, w x * g x ≤ (∑ x ∈ S, g x) / K := by
  obtain ⟨S, hS, hm⟩ := top_set hk g
  obtain ⟨i, hi, hmin⟩ := exists_min_image S g (card_pos.mp (hS ▸ hK))
  refine ⟨S, hS,?_⟩; intro w hw hn
  let a := g i
  have h (j) : w j * (g j - a) ≤ if j ∈ S then (g j - a) / K else 0 := by
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right
        (by simpa only [one_div] using (hw j).2) (sub_nonneg.mpr (hmin j hj))
    · rw [ite_eq_right hj]
      exact mul_nonpos_of_nonneg_of_nonpos (hw j).1 (sub_nonpos.mpr (hm i hi j hj))
  have hh := sum_le_sum (s := univ) (fun j _ ↦ h j)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul, sum_ite_mem, univ_inter,
    ← sum_div, sum_const, nsmul_eq_mul, hS, sub_div, mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr hK.ne' : (K : ℝ) ≠ 0)] at hh
  linarith

private lemma row_compl {N D M : ℕ} [NeZero D] (F : Table N D M) (T : Test D M) (x : Fin N) :
    row F Tᶜ x = 1 - row F T x := by
  have h d : hit Tᶜ d (F (x, d)) = 1 - hit T d (F (x, d)) := by
    by_cases hm : (d, F (x, d)) ∈ T <;> simp [hit, hm]
  change (∑ d, hit Tᶜ d (F (x, d))) / D = 1 - (∑ d, hit T d (F (x, d))) / D
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sub_div, div_self (Nat.cast_ne_zero.mpr (NeZero.ne D) : (D : ℝ) ≠ 0)]

private lemma density_compl {D M : ℕ} [NeZero D] [NeZero M] (T : Test D M) :
    (Tᶜ.card : ℝ) / (D * M) = 1 - T.card / (D * M : ℝ) := by
  rw [card_compl, Nat.cast_sub (card_le_univ _), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, sub_div, div_self (mul_ne_zero
      (Nat.cast_ne_zero.mpr (NeZero.ne D) : (D : ℝ) ≠ 0)
      (Nat.cast_ne_zero.mpr (NeZero.ne M)))]

private lemma detect {N D M K : ℕ} [NeZero D] [NeZero M] (hK : 0 < K) (hk : K ≤ N)
    (F : Table N D M) {e : ℝ} (hbad : ¬ Strong F K e) : ∃ S : Finset (Fin N), S.card = K ∧
    ∃ T : Test D M, e < (∑ x ∈ S, row F T x) / K - T.card / (D * M : ℝ) := by
  unfold Strong at hbad; push Not at hbad
  obtain ⟨w, hw, hn, T, h⟩ := hbad
  have pos : ∃ U : Test D M, e < ∑ x, w x * row F U x - U.card / (D * M : ℝ) := by
    rcases (lt_abs.mp h) with hp | hm
    · exact ⟨T, hp⟩
    · refine ⟨Tᶜ, ?_⟩; simp only [row_compl, density_compl, mul_sub, mul_one, sum_sub_distrib, hn]
      linarith
  obtain ⟨U, hU⟩ := pos
  obtain ⟨S, hS, hs⟩ := capped_max hK hk (row F U)
  exact ⟨S, hS, U, lt_of_lt_of_le hU (sub_le_sub_right (hs w hw hn) _)⟩

/-- **Equivalence with flat-support one-sided tests.**
For $1\le K\le N$ and nonempty seed and output alphabets, the strong guarantee for every
normalized source of cap $1/K$ is equivalent to upper event-discrepancy bounds for uniform
laws on all $K$-element subsets. Complementing a joint event gives the other sign without
changing the support or introducing an additional factor in the probability estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; For the source’s all-source guarantee, equivalence to one-sided
flat-support tests is proved here by extremization and event complementation. -/
theorem strong_iff_flat {N D M K : ℕ} [NeZero D] [NeZero M] (hK : 0 < K) (hk : K ≤ N)
    (F : Fin N × Fin D → Fin M) (e : ℝ) : Strong F K e ↔
    ∀ S : Finset (Fin N), S.card = K → ∀ T : Finset (Fin D × Fin M),
      (∑ x ∈ S, row F T x) / K - T.card / (D * M : ℝ) ≤ e := by
  classical
  constructor
  · intro H S hs T
    let w (x : Fin N) : ℝ := if x ∈ S then 1 / K else 0
    have hpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    have hw x : 0 ≤ w x ∧ w x ≤ 1 / K := by unfold w; split_ifs <;> simp [hpos.le]
    have hn : ∑ x, w x = 1 := by simp [w, hs, hpos.ne']
    have hh := (abs_le.mp (H w hw hn T)).2
    simpa [w, ite_mul, ← mul_sum, div_eq_inv_mul] using hh
  · intro H; by_contra h
    obtain ⟨S, hs, T, ht⟩ := detect hK hk F h
    exact ht.not_ge (H S hs T)

private lemma integral_hit {D M : ℕ} [NeZero M] (T : Test D M) (d : Fin D) :
    ∫ y, hit T d y ∂(PMF.uniformFintype (Fin M)).toMeasure = (∑ y, hit T d y) / M := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← mul_sum, div_eq_inv_mul]

/-- **A fixed flat support and a seed-dependent test.**
For $K,M>0$ and $D$ seed values, on one fixed $K$-element support the excess of a joint event
$T\subseteq[D]\times[M]$ reaches $e\ge0$ with probability at most $\exp(-2KDe^2)$ over
the random table. Its $KD$ indicators are independent, but their means are the densities
of the seed-specific sections of $T$ and need not agree. Empty averages are zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The source suggests extending the random proof; here a fixed
support and joint event have tail exp(−2KDe²), allowing seed-dependent hit means. -/
theorem flat_tail {N D M K : ℕ} [NeZero M] (S : Finset (Fin N)) (hS : S.card = K)
    (hK : 0 < K) (T : Finset (Fin D × Fin M)) {e : ℝ} (he : 0 ≤ e) :
    (randomTable N D M).real {F | e ≤ (∑ x ∈ S, row F T x) / K - T.card / (D * M : ℝ)} ≤
      exp (-2 * K * D * e ^ 2) := by
  classical
  let E := (Fintype.equivFinOfCardEq (α := S × Fin D) (n := K * D) (by simp [hS])).symm
  let idx (i : Fin (K * D)) : Fin N × Fin D := ((E i).1.val,(E i).2)
  have inj : Function.Injective idx := fun i j h ↦ E.injective (Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Fin N × Fin D ↦ z.2) h))
  let Z (i : Fin (K * D)) (F : Table N D M) := hit T (idx i).2 (F (idx i))
  have hm (d : Fin D) : Measurable (hit T d) := Measurable.of_discrete
  have hi : iIndepFun Z (randomTable N D M) := (iIndepFun_pi
    (μ := fun _ : Fin N × Fin D ↦ (PMF.uniformFintype (Fin M)).toMeasure)
    (X := fun j ↦ hit T j.2) (fun j ↦ (hm j.2).aemeasurable)).precomp inj
  have hu i : (∫ F, Z i F ∂randomTable N D M) = (∑ y, hit T (idx i).2 y) / M :=
    (integral_comp_eval (μ := fun _ : Fin N × Fin D ↦ (PMF.uniformFintype (Fin M)).toMeasure)
      (i := idx i) (f := hit T (idx i).2) (hm _).aestronglyMeasurable).trans (integral_hit T _)
  have hh := measureReal_avg_sub_ge_le hi
    (fun i ↦ ((hm (idx i).2).comp (measurable_pi_apply (idx i))).aemeasurable)
    (a := 0) (b := 1) (fun i ↦ Filter.Eventually.of_forall (fun F ↦ by
      dsimp [Z, hit]; split_ifs <;> norm_num)) he
  have hs (G : S × Fin D → ℝ) : ∑ i, G (E i) = ∑ x : S, ∑ d, G (x, d) :=
    (E.sum_comp G).trans (Fintype.sum_prod_type G)
  have h₁ F : (1 / (K * D : ℝ))*∑ i, Z i F = (∑ x ∈ S, row F T x) / K := by
    rw [hs (fun j ↦ hit T j.2 (F (j.1.val, j.2))), sum_coe_sort S (fun x ↦ ∑ d, hit T d (F (x, d)))]
    simp only [row, hit, ← sum_div]; ring
  have h₂ : (1 / (K * D : ℝ)) * (∑ i, ∫ F, Z i F ∂randomTable N D M) = T.card / (D * M : ℝ) := by
    simp only [hu]; rw [hs (fun j ↦ (∑ y, hit T j.2 y) / M)]
    simp only [sum_const, card_univ, Fintype.card_coe, hS, nsmul_eq_mul, ← sum_div]
    have hT : (∑ z : Fin D × Fin M, hit T z.1 z.2) = T.card := by simp [hit]
    rw [← Fintype.sum_prod_type (fun z : Fin D × Fin M ↦ hit T z.1 z.2), hT]
    field_simp [(Nat.cast_ne_zero.mpr hK.ne' : (K : ℝ) ≠ 0)]
  simpa only [Nat.cast_mul, h₁, h₂, sub_zero, one_pow, div_one, ← mul_assoc] using hh

/-- **Strong failure probability for all capped laws simultaneously.**
For positive $D,M$ and $1\le K\le N$, the probability that a random full table fails at
error $e\ge0$ for even one source of atom cap $1/K$ is at most
$\min(1,\binom NK 2^{DM}\exp(-2KDe^2))$. The event count is over the joint seed-output
alphabet; the source count uses only $K$-element subsets, by the top-support inequality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The source states existence; here the finite union over K-supports
and joint events gives min(1, binom(N,K)·2^(DM)·exp(−2KDe²)). -/
theorem failure_le (N D M K : ℕ) [NeZero D] [NeZero M] (hK : 0 < K) (hk : K ≤ N)
    {e : ℝ} (he : 0 ≤ e) : (randomTable N D M).real {F | ¬ Strong F K e} ≤
    min 1 ((N.choose K : ℝ) * 2 ^ (D * M) * exp (-2 * K * D * e ^ 2)) := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard K
  let A (p : U × Test D M) := {F : Table N D M | e ≤
    (∑ x ∈ p.1.val, row F p.2 x) / K - p.2.card / (D * M : ℝ)}
  have hs : {F : Table N D M | ¬ Strong F K e} ⊆ ⋃ p, A p := by
    intro F h; obtain ⟨S, hS, T, hT⟩ := detect hK hk F h
    exact Set.mem_iUnion.mpr ⟨(⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩, T), hT.le⟩
  refine le_min measureReal_le_one ((measureReal_mono hs).trans ?_)
  apply (measureReal_iUnion_fintype_le A).trans
  calc _ ≤ ∑ _ : U × Test D M, exp (-2 * K * D * e ^ 2) := sum_le_sum fun p _ ↦
           flat_tail p.1.val (mem_powersetCard.mp p.1.property).2 hK p.2 he
       _ = _ := by simp [U, Test, Fintype.card_finset]

/-- **Numerical existence criterion for a strong extractor.**
If $1\le K\le N$, $D,M>0$, $e\ge0$, and the displayed support-and-event bound is below one,
there is one table on $N$ inputs and $D$ seeds with $M$ output values that works for every
source of cap $1/K$. The same table must handle all distinguishing events on the joint pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The book gives asymptotic bit lengths; here a strict count bound
below one certifies one table simultaneously for every capped source. -/
theorem exists_of_count (N D M K : ℕ) [NeZero D] [NeZero M] (hK : 0 < K) (hk : K ≤ N)
    {e : ℝ} (he : 0 ≤ e) (h : (N.choose K : ℝ) * 2 ^ (D * M) * exp (-2 * K * D * e ^ 2) < 1) :
    ∃ F : Fin N × Fin D → Fin M, Strong F K e := by
  by_contra! hall
  have hh := (failure_le N D M K hK hk he).trans_lt ((min_le_right ..).trans_lt h)
  rw [show {F : Table N D M | ¬ Strong F K e} = Set.univ from Set.eq_univ_of_forall hall] at hh
  simp at hh

private lemma choose_bound {K N g : ℕ} (hk : 0 < K) (hle : K ≤ N) (hg : N ≤ K * 2 ^ g) :
    (N.choose K : ℝ) ≤ exp (K * (1 + g : ℝ)) := by
  have h₁ : (N.choose K : ℝ) ≤ (exp 1 / K * N) ^ K := (single_le_sum (f := fun i ↦ (N.choose i : ℝ))
    (fun i _ ↦ Nat.cast_nonneg _) (self_mem_range_succ K)).trans (sum_choose_le_exp_pow hle)
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr hk
  have hN : (N : ℝ) ≤ K * (2 : ℝ) ^ g := by exact_mod_cast hg
  have htwo : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hh : exp 1 / K * N ≤ exp (1 + g) := by
    rw [exp_add, show (g : ℝ) = g * 1 by ring, exp_nat_mul]
    calc _ ≤ exp 1 / K * (K * (2 : ℝ) ^ g) := by gcongr
         _ = exp 1 * (2 : ℝ) ^ g := by field_simp
         _ ≤ _ := by gcongr
  rw [exp_nat_mul]; exact h₁.trans (pow_le_pow_left₀ (by positivity) hh K)

/-- **Alphabet and seed tradeoff in finite cardinalities.**
Write $N\le K2^g$ with $1\le K\le N$. With $e>0$ and positive $D,M$, it suffices to have
$M\le Ke^2$ and $De^2>1+g$. Thus the seed budget depends on a logarithmic measure of the
ratio $N/K$, not on the full input size. No efficient implementation is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The source leaves additive constants unspecified; here N≤K·2ᵍ,
M≤Ke² and De²>1+g are sufficient finite conditions. -/
theorem exists_of_parameters {N D M K g : ℕ} [NeZero D] [NeZero M] (hK : 0 < K) (hk : K ≤ N)
    (hg : N ≤ K * 2 ^ g) {e : ℝ} (he : 0 < e)
    (hM : (M : ℝ) ≤ K * e ^ 2) (hD : 1 + (g : ℝ) < D * e ^ 2) :
    ∃ F : Fin N × Fin D → Fin M, Strong F K e := by
  apply exists_of_count _ _ _ _ hK hk he.le
  have hz : (2 : ℝ) ^ (D * M) ≤ exp ((D : ℝ) * M) := by
    rw [← Nat.cast_mul, show ((D * M : ℕ) : ℝ) = (D * M : ℕ)* (1 : ℝ) by simp, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_bound hK hk hg) hz (by positivity) (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add, ← exp_add, exp_lt_one_iff]
  nlinarith only [mul_lt_mul_of_pos_left hD (Nat.cast_pos.mpr hK : (0 : ℝ) < K),
    mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg D)]

/-- **Calibrated binary input, seed and output lengths.**
For $k\le n$, target error $2^{-b}$ and $m+2b\le k$, take
$d=2b+\lceil\log_2(n-k+2)\rceil$ seed bits. A single table on $2^n$ inputs and $2^d$
seeds strongly extracts $m$ output bits for all sources of cap $2^{-k}$. Here natural
subtraction is clipped, and $n-k$ is the ordinary difference under the hypothesis. The
additive two keeps the seed formula defined when $n=k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.17, p. 179; The source gives m=k−2log₂(1/ε)−O(1) and
d=log₂(n−k)+2log₂(1/ε)+O(1); here ε=2⁻ᵇ, m≤k−2b and d=2b+⌈log₂(n−k+2)⌉. -/
theorem dyadic (n k m b : ℕ) (hk : k ≤ n) (hm : m + 2 * b ≤ k) :
    let d := 2 * b + Nat.clog 2 (n - k + 2)
    ∃ F : Fin (2 ^ n) × Fin (2 ^ d) → Fin (2 ^ m), Strong F (2 ^ k) (1 / (2 : ℝ) ^ b) := by
  intro d
  apply exists_of_parameters (g := n - k) (by positivity) (Nat.pow_le_pow_right (by decide) hk)
    (by rw [← pow_add, Nat.add_sub_of_le hk]) (by positivity)
  · push_cast
    have hp : (2 : ℝ) ^ k = 2 ^ (k - 2 * b) * (2 ^ b) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc (2 : ℝ) ^ m ≤ 2 ^ (k - 2 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
         _ = _ := by rw [hp]; field_simp
  · dsimp [d]; push_cast
    have hp : (2 : ℝ) ^ (2 * b) = (2 ^ b) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
    have hc := Nat.le_pow_clog (by decide : 1 < 2) (n - k + 2)
    have hc' : ((n - k : ℕ) : ℝ) + 2 ≤ (2 : ℝ) ^ Nat.clog 2 (n - k + 2) := by exact_mod_cast hc
    rw [pow_add, hp]; field_simp; linarith

end InformationTheory.RandomStrongExtractor
