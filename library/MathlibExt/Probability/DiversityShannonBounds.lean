/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.Probability.DiversityStatistics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Convex.GreedyMajorization

/-!
# Superpolynomial Shannon count and combined Gini–Simpson / Shannon bounds

This module proves two Shannon-entropy results of Moon and Rosenberg (2026):

* `shannonCount_superpolynomial` (Theorem 9): the number `σ(N)` of distinct values of the Shannon
  index across samples of size `N` grows faster than every nonzero real polynomial.
* `diversitySmin_diversityMmax_le_shannon_le` (Theorem 3): combined Gini–Simpson bounds
  `S_min(M_max(I, J)) ≤ S ≤ S_max(I, M_min(J))` on the Shannon index `S = -∑ p_i log p_i`.

## References

* Bradley K. Moon and Noah A. Rosenberg, *Integer Sequences for Diversity Statistics*,
  Journal of Integer Sequences 29 (2026), Article 26.1.5, Theorem 3 and Theorem 9.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Rosenberg/rosen5.html
-/

@[expose] public section

namespace MathlibExt.Probability.DiversityStatisticsWanted

private lemma sum_flatMap_eq {α β : Type*} [AddCommMonoid α] (l : List β) (f : β → List α) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma shannonValues_finite (N : ℕ) :
    {v : ℝ | ∃ l : List ℕ, l.sum = N ∧
      v = -(l.map (fun a => ((a : ℝ) / N) * Real.log ((a : ℝ) / N))).sum}.Finite := by
  let term (a : ℕ) : ℝ := ((a : ℝ) / N) * Real.log ((a : ℝ) / N)
  let value (p : Nat.Partition N) : ℝ := -(p.parts.map term).sum
  refine (Set.finite_range value).subset ?_
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨Nat.Partition.ofSums N l (by simpa only [Multiset.sum_coe] using hl), ?_⟩
  change -(((l : Multiset ℕ).filter (· ≠ 0)).map term).sum =
    -((l.flatMap (fun a : ℕ => [(a : ℝ)])).map (fun a => (a / N) * Real.log (a / N))).sum
  rw [← List.map_eq_flatMap, List.map_map]
  simp only [Multiset.filter_coe, Multiset.map_coe, Multiset.sum_coe, neg_inj]
  change ((l.filter (· ≠ 0)).map term).sum = (l.map term).sum
  simp only [ne_eq, decide_not]
  clear hl
  have hterm0 : term 0 = 0 := by simp [term]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a
      simp [ih, hterm0]
    · simp [ha, ih]

private lemma list_shannon_eq_log_sub {N : ℕ} (hN : 1 ≤ N) (l : List ℕ) (hl : l.sum = N)
    (hpos : ∀ a ∈ l, 0 < a) :
    -(l.map (fun a : ℕ => ((a : ℝ) / N) * Real.log ((a : ℝ) / N))).sum =
      Real.log N - ((N : ℝ)⁻¹ * (l.map (fun a : ℕ => (a : ℝ) * Real.log a)).sum) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmap : l.map (fun a : ℕ => ((a : ℝ) / N) * Real.log ((a : ℝ) / N)) =
      l.map (fun a : ℕ =>
        (N : ℝ)⁻¹ * ((a : ℝ) * Real.log a) - (N : ℝ)⁻¹ * Real.log N * (a : ℝ)) := by
    refine List.map_congr_left fun a ha => ?_
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos a ha).ne'
    rw [Real.log_div ha0 hN0]
    ring
  rw [hmap]
  have hsplit : ∀ (xs : List ℕ),
      (xs.map (fun a : ℕ => (N : ℝ)⁻¹ * ((a : ℝ) * Real.log a) -
        (N : ℝ)⁻¹ * Real.log N * (a : ℝ))).sum =
      (N : ℝ)⁻¹ * (xs.map (fun a : ℕ => (a : ℝ) * Real.log a)).sum -
        (N : ℝ)⁻¹ * Real.log N * (xs.sum : ℝ) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      ring
  rw [hsplit l, hl]
  field_simp [hN0]
  ring

private lemma prime_tuple_prod_injective (m : ℕ) :
    Function.Injective fun c : Fin m → ℕ =>
      ∏ j : Fin m, (Nat.nth Nat.Prime j.val) ^ (c j * Nat.nth Nat.Prime j.val) := by
  intro c₁ c₂ heq
  funext i
  let p : Fin m → ℕ := fun j => Nat.nth Nat.Prime j.val
  have hp : ∀ j, (p j).Prime :=
    fun j => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.val
  have hp_inj : Function.Injective p := fun j₁ j₂ h =>
    Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  have hfac (c : Fin m → ℕ) :
      (∏ j : Fin m, (p j) ^ (c j * p j)).factorization (p i) = c i * p i := by
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
    have hterm (j : Fin m) :
        ((p j) ^ (c j * p j)).factorization (p i) = if j = i then c i * p i else 0 := by
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        (hp j).factorization, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji
        simp
      · have hne : p j ≠ p i := fun h => hji (hp_inj h)
        simp [hji, hne]
    simp_rw [hterm]
    simp
  have hmul : c₁ i * p i = c₂ i * p i := by
    dsimp only at heq
    rw [← hfac c₁, ← hfac c₂]
    exact congrArg (fun n => n.factorization (p i)) heq
  exact Nat.eq_of_mul_eq_mul_right (hp i).pos hmul

private lemma shannonCount_ge_pow (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let P := Nat.nth Nat.Prime (m - 1)
    (N / (m * P)) ^ m ≤ shannonCount N := by
  intro P
  let p : Fin m → ℕ := fun j => Nat.nth Nat.Prime j.val
  have hp : ∀ j, (p j).Prime :=
    fun j => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.val
  have hp_le (j : Fin m) : p j ≤ P :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  let M := N / (m * P)
  let mkList (c : Fin m → Fin M) : List ℕ :=
    (List.finRange m).flatMap (fun j => List.replicate (c j).val (p j)) ++
      List.replicate (N - ∑ j : Fin m, (c j).val * p j) 1
  have hsum_le (c : Fin m → Fin M) : ∑ j : Fin m, (c j).val * p j ≤ N := by
    calc
      ∑ j : Fin m, (c j).val * p j ≤ ∑ _j : Fin m, M * P := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact Nat.mul_le_mul (Nat.le_of_lt (c j).isLt) (hp_le j)
      _ = m * (M * P) := by simp [Finset.sum_const, smul_eq_mul]
      _ = M * (m * P) := by ring
      _ ≤ N := Nat.div_mul_le_self N (m * P)
  have hlist_sum (c : Fin m → Fin M) : (mkList c).sum = N := by
    dsimp only [mkList]
    rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, sum_flatMap_eq]
    have hfin : ((List.finRange m).map fun j => (List.replicate (c j).val (p j)).sum).sum =
        ∑ j : Fin m, (c j).val * p j := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [List.sum_replicate, smul_eq_mul]
    rw [hfin]
    exact Nat.add_sub_of_le (hsum_le c)
  have hlist_pos (c : Fin m → Fin M) : ∀ a ∈ mkList c, 0 < a := by
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h1
      rw [List.mem_replicate.mp hj |>.2]
      exact (hp j).pos
    · rw [(List.mem_replicate.mp h2).2]
      exact Nat.one_pos
  have hlist_log (c : Fin m → Fin M) :
      ((mkList c).map (fun a : ℕ => (a : ℝ) * Real.log a)).sum =
        Real.log ((∏ j : Fin m, (p j) ^ ((c j).val * p j) : ℕ) : ℝ) := by
    dsimp only [mkList]
    rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      Nat.cast_one, Real.log_one, mul_zero, smul_zero, add_zero, List.map_flatMap,
      sum_flatMap_eq]
    have hfin :
        ((List.finRange m).map fun j =>
            ((List.replicate (c j).val (p j)).map fun a : ℕ => (a : ℝ) * Real.log a).sum).sum =
          ∑ j : Fin m, Real.log (((p j) ^ ((c j).val * p j) : ℕ) : ℝ) := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_pow, Real.log_pow,
        Nat.cast_mul]
      ring
    rw [hfin, Nat.cast_prod, Real.log_prod]
    intro j _
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp j).ne_zero)
  let S (c : Fin m → Fin M) : ℝ :=
    -((mkList c).map (fun a : ℕ => ((a : ℝ) / N) * Real.log ((a : ℝ) / N))).sum
  have hS_eq (c : Fin m → Fin M) :
      S c = Real.log N -
        (N : ℝ)⁻¹ * Real.log ((∏ j : Fin m, (p j) ^ ((c j).val * p j) : ℕ) : ℝ) := by
    dsimp only [S]
    rw [list_shannon_eq_log_sub hN (mkList c) (hlist_sum c) (hlist_pos c), hlist_log c]
  have hS_inj : Function.Injective S := by
    intro c₁ c₂ heq
    rw [hS_eq c₁, hS_eq c₂] at heq
    have hN0 : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hlog_eq : Real.log ((∏ j : Fin m, (p j) ^ ((c₁ j).val * p j) : ℕ) : ℝ) =
        Real.log ((∏ j : Fin m, (p j) ^ ((c₂ j).val * p j) : ℕ) : ℝ) := by
      have hsub : (N : ℝ)⁻¹ * Real.log ((∏ j : Fin m, (p j) ^ ((c₁ j).val * p j) : ℕ) : ℝ) =
          (N : ℝ)⁻¹ * Real.log ((∏ j : Fin m, (p j) ^ ((c₂ j).val * p j) : ℕ) : ℝ) := by
        linarith
      exact mul_left_cancel₀ hN0 hsub
    have hpos_prod (c : Fin m → Fin M) :
        (0 : ℝ) < ((∏ j : Fin m, (p j) ^ ((c j).val * p j) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun j _ => pow_pos (hp j).pos _
    have hnat_eq : (∏ j : Fin m, (p j) ^ ((c₁ j).val * p j)) =
        (∏ j : Fin m, (p j) ^ ((c₂ j).val * p j)) := by
      have hreal := Real.log_injOn_pos (hpos_prod c₁) (hpos_prod c₂) hlog_eq
      exact_mod_cast hreal
    have hval := prime_tuple_prod_injective m hnat_eq
    funext j
    exact Fin.ext (congrFun hval j)
  have hsub : Set.range S ⊆
      {v : ℝ | ∃ l : List ℕ, l.sum = N ∧
        v = -(l.map (fun a => ((a : ℝ) / N) * Real.log ((a : ℝ) / N))).sum} := by
    rintro _ ⟨c, rfl⟩
    refine ⟨mkList c, hlist_sum c, ?_⟩
    change S c = -(((mkList c).flatMap (fun a : ℕ => [(a : ℝ)])).map
      (fun a => (a / N) * Real.log (a / N))).sum
    rw [← List.map_eq_flatMap, List.map_map]
    rfl
  calc
    M ^ m = Fintype.card (Fin m → Fin M) := by simp
    _ = (Set.univ : Set (Fin m → Fin M)).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (S '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hS_inj).symm
    _ = (Set.range S).ncard := by rw [Set.image_univ]
    _ ≤ shannonCount N := Set.ncard_le_ncard hsub (shannonValues_finite N)

/-- **The number of Shannon values grows faster than every polynomial.** Let $\sigma(N)$ be the
number of distinct real numbers $-\sum_{i=1}^{k} (a_i / N) \log (a_i / N)$ over all finite sequences
$(a_1, \dots, a_k)$ of natural numbers with $a_1 + \dots + a_k = N$, where a term with $a_i = 0$
counts as $0$ (for $N \ge 1$, the number of possible values of the Shannon index across samples of
size $N$). Then for every nonzero polynomial $q$ with real coefficients, $\sigma(N) / |q(N)| \to
\infty$ as $N \to \infty$.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics",
Theorem 9. -/
theorem shannonCount_superpolynomial
    (q : Polynomial ℝ) (hq : q ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ => (shannonCount N : ℝ) / |q.eval (N : ℝ)|)
      Filter.atTop Filter.atTop := by
  let d := q.natDegree
  let m := d + 1
  let P := Nat.nth Nat.Prime d
  have hP_pos : 0 < P := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime d).pos
  let K : ℕ := m * P
  have hK_pos : 0 < K := Nat.mul_pos (Nat.succ_pos d) hP_pos
  let C : ℝ := (∑ i ∈ Finset.range (d + 1), |q.coeff i|) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (d + 1), |q.coeff i| :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hq_bound (N : ℕ) (hN : 1 ≤ N) : |q.eval (N : ℝ)| ≤ C * (N : ℝ) ^ d := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [Polynomial.eval_eq_sum_range]
    calc
      |∑ i ∈ Finset.range (d + 1), q.coeff i * (N : ℝ) ^ i|
        ≤ ∑ i ∈ Finset.range (d + 1), |q.coeff i * (N : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (d + 1), |q.coeff i| * (N : ℝ) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (a := (N : ℝ) ^ i) (pow_nonneg (Nat.cast_nonneg N) i)]
      _ ≤ ∑ i ∈ Finset.range (d + 1), |q.coeff i| * (N : ℝ) ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 hid) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range (d + 1), |q.coeff i|) * (N : ℝ) ^ d := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (N : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg N) d)
  have hq_ne_zero : ∀ᶠ N : ℕ in Filter.atTop, q.eval (N : ℝ) ≠ 0 := by
    have hfin : ((Nat.cast : ℕ → ℝ) ⁻¹' (q.roots.toFinset : Set ℝ)).Finite :=
      (q.roots.toFinset.finite_toSet).preimage (fun a _ b _ h => Nat.cast_injective h)
    have hbdd : BddAbove ((Nat.cast : ℕ → ℝ) ⁻¹' (q.roots.toFinset : Set ℝ)) := hfin.bddAbove
    obtain ⟨N₀, hN₀⟩ := hbdd
    filter_upwards [Filter.eventually_ge_atTop (N₀ + 1)] with N hN hzero
    have hmem : (N : ℝ) ∈ q.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hzero)
    have hle : N ≤ N₀ := hN₀ hmem
    omega
  let α : ℝ := 1 / (C * (2 * (K : ℝ)) ^ m)
  have hα_pos : 0 < α := by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK_pos
    positivity
  have hlin : Filter.Tendsto (fun N : ℕ => α * (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hα_pos tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * K)), hq_ne_zero] with N hN hqN
  have hN1 : 1 ≤ N := (le_max_left 1 (2 * K)).trans hN
  have hN2K : 2 * K ≤ N := (le_max_right 1 (2 * K)).trans hN
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  have hdiv_ge : (N : ℝ) / (2 * (K : ℝ)) ≤ ((N / K : ℕ) : ℝ) := by
    have hlt : N < (N / K + 1) * K := by
      have := Nat.div_add_mod N K
      have := Nat.mod_lt N hK_pos
      nlinarith
    have hlt' : (N : ℝ) < ((N / K : ℕ) : ℝ) * (K : ℝ) + (K : ℝ) := by
      have : (N : ℝ) < (((N / K + 1) * K : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this
      linarith
    have hN2K' : 2 * (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2K
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcount : ((N / K : ℕ) : ℝ) ^ m ≤ (shannonCount N : ℝ) := by
    exact_mod_cast shannonCount_ge_pow m N (Nat.succ_pos d) hN1
  have hpow_ge : ((N : ℝ) / (2 * (K : ℝ))) ^ m ≤ (shannonCount N : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hdiv_ge m).trans hcount
  have habs_pos : 0 < |q.eval (N : ℝ)| := abs_pos.mpr hqN
  have hden_le : |q.eval (N : ℝ)| ≤ C * (N : ℝ) ^ d := hq_bound N hN1
  calc
    α * (N : ℝ) = ((N : ℝ) / (2 * (K : ℝ))) ^ m / (C * (N : ℝ) ^ d) := by
      dsimp only [α, m]
      rw [div_pow, pow_succ (N : ℝ) d]
      field_simp [hC_pos.ne', hK'.ne', hN'.ne']
    _ ≤ (shannonCount N : ℝ) / (C * (N : ℝ) ^ d) :=
      div_le_div_of_nonneg_right hpow_ge (by positivity)
    _ ≤ (shannonCount N : ℝ) / |q.eval (N : ℝ)| :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) habs_pos hden_le

private lemma prob_sum_sq_bounds {I : ℕ} (hI : 2 ≤ I) (p : Fin I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp2 : ∃ i j, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0) :
    1 / (I : ℝ) ≤ ∑ i, p i ^ 2 ∧ ∑ i, p i ^ 2 < 1 := by
  have hI' : (0 : ℝ) < I := by exact_mod_cast (by omega : 0 < I)
  constructor
  · have hnn : 0 ≤ ∑ i : Fin I, (p i - 1 / (I : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin I, (p i - 1 / (I : ℝ)) ^ 2 = (∑ i, p i ^ 2) - 1 / (I : ℝ) := by
      have hterm (i : Fin I) :
          (p i - 1 / (I : ℝ)) ^ 2 = p i ^ 2 - 2 / (I : ℝ) * p i + (1 / (I : ℝ)) ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hI'.ne']
      ring
    linarith
  · obtain ⟨i₀, j₀, hij, hi0, hj0⟩ := hp2
    have hpi : 0 < p i₀ := lt_of_le_of_ne (hp0 i₀) hi0.symm
    have hpj : 0 < p j₀ := lt_of_le_of_ne (hp0 j₀) hj0.symm
    have hle_i (i : Fin I) : p i ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun k _ => hp0 k) (Finset.mem_univ i)
    have hpi_lt : p i₀ < 1 := by
      have hsum2 : p i₀ + p j₀ ≤ ∑ k, p k := by
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
        have hj_mem : j₀ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
        have h2 : p j₀ ≤ ∑ k ∈ Finset.univ.erase i₀, p k :=
          Finset.single_le_sum (fun k _ => hp0 k) hj_mem
        linarith
      linarith
    calc
      ∑ i, p i ^ 2 < ∑ i, p i := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · nlinarith [hp0 i, hle_i i]
        · nlinarith
      _ = 1 := hp1

private theorem max_entry_bounds {I : ℕ} (hI : 2 ≤ I) (p : Fin I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp2 : ∃ i j, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0)
    (M : ℝ) (hM : IsGreatest (Set.range p) M) :
    diversityMmin (∑ i, p i ^ 2) ≤ M ∧ M ≤ diversityMmax I (∑ i, p i ^ 2) := by
  let J : ℝ := ∑ i, p i ^ 2
  have hI' : (2 : ℝ) ≤ I := by exact_mod_cast hI
  have hI_pos : (0 : ℝ) < I := by linarith
  have ⟨hJ_ge, hJ_lt⟩ := prob_sum_sq_bounds hI p hp0 hp1 hp2
  have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_ge
  have hcap (i : Fin I) : p i ≤ M := hM.2 (Set.mem_range_self i)
  have hM_ge_inv : 1 / (I : ℝ) ≤ M := by
    have hsum_le : 1 ≤ (I : ℝ) * M := by
      calc
        1 = ∑ i, p i := hp1.symm
        _ ≤ ∑ _i : Fin I, M := Finset.sum_le_sum fun i _ => hcap i
        _ = (I : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (div_le_iff₀ hI_pos).mpr (by linarith)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge_inv
  have hM_lt_one : M < 1 := by
    obtain ⟨k, hk⟩ := hM.1
    obtain ⟨i₀, j₀, hij, hi0, hj0⟩ := hp2
    have hne : ∃ l : Fin I, l ≠ k ∧ 0 < p l := by
      by_cases hik : i₀ = k
      · exact ⟨j₀, hik ▸ hij.symm, lt_of_le_of_ne (hp0 j₀) hj0.symm⟩
      · exact ⟨i₀, hik, lt_of_le_of_ne (hp0 i₀) hi0.symm⟩
    obtain ⟨l, hlk, hpl⟩ := hne
    have hsum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
    have hle : p l ≤ ∑ i ∈ Finset.univ.erase k, p i :=
      Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)
    linarith
  constructor
  · let q : ℕ := ⌊1 / M⌋₊
    let r : ℝ := 1 - (q : ℝ) * M
    have hq_le : (q : ℝ) ≤ 1 / M := Nat.floor_le (by positivity)
    have hq_lt : 1 / M < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr0 : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hM_pos).mp hq_le)
    have hrM : r < M := by
      dsimp only [r]
      nlinarith [(div_lt_iff₀ hM_pos).mp hq_lt]
    have hq_ge_one : 1 ≤ q := Nat.le_floor (by simpa using (one_le_div hM_pos).mpr hM_lt_one.le)
    have hsum_qr : (q : ℝ) * M + r = 1 := by dsimp only [r]; ring
    have hconv : ConvexOn ℝ (Set.Icc 0 M) (fun y : ℝ => y ^ 2) :=
      ⟨convex_Icc 0 M, fun x _ y _ a b ha hb hab => by
        simp only [smul_eq_mul]
        have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq]
          ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
    have hJ_le_qr : J ≤ (q : ℝ) * M ^ 2 + r ^ 2 :=
      hconv.sum_le_mul_add_of_sum_eq (s := Finset.univ) (x := p) (by simp)
        (fun i _ => ⟨hp0 i, hcap i⟩) ⟨hr0, hrM.le⟩ (hp1.trans hsum_qr.symm)
    let Kz : ℤ := ⌈J⁻¹⌉
    have hinv_gt_one : 1 < J⁻¹ := (one_lt_inv₀ hJ_pos).mpr hJ_lt
    have hKz_ge2 : (2 : ℤ) ≤ Kz := by
      have : (1 : ℤ) < Kz := Int.lt_ceil.mpr (by exact_mod_cast hinv_gt_one)
      omega
    have hK_ge2 : (2 : ℝ) ≤ (Kz : ℝ) := by exact_mod_cast hKz_ge2
    have hK_pos : (0 : ℝ) < (Kz : ℝ) := by linarith
    have hKm1_pos : (0 : ℝ) < (Kz : ℝ) - 1 := by linarith
    have hle_K : J⁻¹ ≤ (Kz : ℝ) := Int.le_ceil J⁻¹
    have hK_lt : (Kz : ℝ) - 1 < J⁻¹ := by
      have := Int.ceil_lt_add_one J⁻¹
      linarith
    have hKJ_ge : 1 ≤ (Kz : ℝ) * J := by
      have := (inv_le_iff_one_le_mul₀ hJ_pos).mp hle_K
      linarith
    have hJ_le_inv_q : J ≤ 1 / (q : ℝ) := by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hJ_le_M : J ≤ M := by nlinarith
      exact hJ_le_M.trans ((le_div_iff₀ hq_pos).mpr (by
        have := (le_div_iff₀ hM_pos).mp hq_le
        linarith))
    have hq_le_K : (q : ℤ) ≤ Kz := by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hq_le_inv : (q : ℝ) ≤ J⁻¹ := by
        rw [le_inv_comm₀ hq_pos hJ_pos]
        simpa only [one_div] using hJ_le_inv_q
      have hq_le_real : ((q : ℤ) : ℝ) ≤ (Kz : ℝ) := by
        simpa only [Int.cast_natCast] using hq_le_inv.trans hle_K
      exact_mod_cast hq_le_real
    dsimp only [diversityMmin]
    change (1 + Real.sqrt (((Kz : ℝ) * J - 1) / ((Kz : ℝ) - 1))) / (Kz : ℝ) ≤ M
    rw [div_le_iff₀ hK_pos]
    by_cases hKq : Kz = q
    · have hK_eq_q : (Kz : ℝ) = (q : ℝ) := by exact_mod_cast hKq
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hJ_eq : J = 1 / (q : ℝ) := by
        have h1 : 1 / (q : ℝ) ≤ J := by
          rw [div_le_iff₀ hq_pos]
          rw [hK_eq_q] at hKJ_ge
          linarith
        linarith
      have hM_ge : 1 / (q : ℝ) ≤ M := by
        have hJ_le_M : J ≤ M := by nlinarith
        linarith
      have hKJ1 : (Kz : ℝ) * J - 1 = 0 := by
        rw [hK_eq_q, hJ_eq]
        field_simp [hq_pos.ne']
        ring
      rw [hKJ1, zero_div, Real.sqrt_zero, add_zero, hK_eq_q]
      have := (div_le_iff₀ hq_pos).mp hM_ge
      linarith
    · by_cases hKq1 : Kz = (q : ℤ) + 1
      · have hK_eq : (Kz : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hKq1
        have hKM_gt : 1 < (Kz : ℝ) * M := by
          rw [hK_eq]
          exact (div_lt_iff₀ hM_pos).mp hq_lt |>.trans_le (by linarith)
        have hsq_le : ((Kz : ℝ) * J - 1) / ((Kz : ℝ) - 1) ≤ ((Kz : ℝ) * M - 1) ^ 2 := by
          rw [div_le_iff₀ hKm1_pos]
          have hrel : (Kz : ℝ) * ((q : ℝ) * M ^ 2 + (1 - (q : ℝ) * M) ^ 2) - 1 =
              ((Kz : ℝ) - 1) * ((Kz : ℝ) * M - 1) ^ 2 := by
            rw [hK_eq]
            ring
          nlinarith [hJ_le_qr]
        have hsqrt_le : Real.sqrt (((Kz : ℝ) * J - 1) / ((Kz : ℝ) - 1)) ≤ (Kz : ℝ) * M - 1 := by
          calc
            Real.sqrt (((Kz : ℝ) * J - 1) / ((Kz : ℝ) - 1))
              ≤ Real.sqrt (((Kz : ℝ) * M - 1) ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = (Kz : ℝ) * M - 1 := Real.sqrt_sq (by linarith)
        linarith
      · have hq1_le : (q : ℝ) + 1 ≤ (Kz : ℝ) - 1 := by
          have : (q : ℤ) + 2 ≤ Kz := by omega
          have hreal : ((q : ℤ) + 2 : ℤ) ≤ Kz := this
          have : (q : ℝ) + 2 ≤ (Kz : ℝ) := by exact_mod_cast hreal
          linarith
        have hJ_lt_inv : J < 1 / ((Kz : ℝ) - 1) := by
          rw [one_div]
          exact (lt_inv_comm₀ hKm1_pos hJ_pos).mp hK_lt
        have hsq_lt : ((Kz : ℝ) * J - 1) / ((Kz : ℝ) - 1) ≤ (1 / ((Kz : ℝ) - 1)) ^ 2 := by
          rw [div_le_iff₀ hKm1_pos]
          have hid : (1 / ((Kz : ℝ) - 1)) ^ 2 * ((Kz : ℝ) - 1) = 1 / ((Kz : ℝ) - 1) := by
            field_simp [hKm1_pos.ne']
          rw [hid]
          have h1 : (Kz : ℝ) * J - 1 ≤ (Kz : ℝ) * (1 / ((Kz : ℝ) - 1)) - 1 := by
            nlinarith [hJ_lt_inv]
          have h2 : (Kz : ℝ) * (1 / ((Kz : ℝ) - 1)) - 1 = 1 / ((Kz : ℝ) - 1) := by
            field_simp [hKm1_pos.ne']
            ring
          linarith
        have hsqrt_le : Real.sqrt (((Kz : ℝ) * J - 1) / ((Kz : ℝ) - 1)) ≤ 1 / ((Kz : ℝ) - 1) := by
          calc
            Real.sqrt (((Kz : ℝ) * J - 1) / ((Kz : ℝ) - 1))
              ≤ Real.sqrt ((1 / ((Kz : ℝ) - 1)) ^ 2) := Real.sqrt_le_sqrt hsq_lt
            _ = 1 / ((Kz : ℝ) - 1) := Real.sqrt_sq (by positivity)
        have hM_gt : 1 / ((Kz : ℝ) - 1) < M := by
          calc
            1 / ((Kz : ℝ) - 1) ≤ 1 / ((q : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hq1_le
            _ < M := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hM_pos).mp hq_lt
              linarith
        have hsum_eq : 1 + 1 / ((Kz : ℝ) - 1) = (Kz : ℝ) * (1 / ((Kz : ℝ) - 1)) := by
          field_simp [hKm1_pos.ne']
          ring
        nlinarith
  · obtain ⟨k, hk⟩ := hM.1
    let s := Finset.univ.erase k
    have hs_card : (s.card : ℝ) = (I : ℝ) - 1 := by
      simp [s, Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ I)]
    have hIm1 : (0 : ℝ) < (I : ℝ) - 1 := by linarith
    have htail_sum : ∑ i ∈ s, p i = 1 - M := by
      have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
      rw [hk, hp1] at h
      linarith
    have htail_sq : ∑ i ∈ s, p i ^ 2 = J - M ^ 2 := by
      have h := Finset.add_sum_erase Finset.univ (fun i => p i ^ 2) (Finset.mem_univ k)
      rw [hk] at h
      linarith
    have hcs : (1 - M) ^ 2 ≤ ((I : ℝ) - 1) * (J - M ^ 2) := by
      have hnn : 0 ≤ ∑ i ∈ s, (p i - (1 - M) / ((I : ℝ) - 1)) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hexp : ∑ i ∈ s, (p i - (1 - M) / ((I : ℝ) - 1)) ^ 2 =
          (J - M ^ 2) - (1 - M) ^ 2 / ((I : ℝ) - 1) := by
        have hterm (i : Fin I) :
            (p i - (1 - M) / ((I : ℝ) - 1)) ^ 2 =
              p i ^ 2 - 2 * (1 - M) / ((I : ℝ) - 1) * p i + ((1 - M) / ((I : ℝ) - 1)) ^ 2 := by
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          htail_sq, htail_sum, Finset.sum_const, nsmul_eq_mul, hs_card]
        field_simp [hIm1.ne']
        ring
      have hdiv : (1 - M) ^ 2 / ((I : ℝ) - 1) ≤ J - M ^ 2 := by linarith
      exact (div_le_iff₀ hIm1).mp hdiv |>.trans_eq (mul_comm _ _)
    have hsq_le : ((I : ℝ) * M - 1) ^ 2 ≤ ((I : ℝ) * J - 1) * ((I : ℝ) - 1) := by
      have hid : ((I : ℝ) * J - 1) * ((I : ℝ) - 1) - ((I : ℝ) * M - 1) ^ 2 =
          (I : ℝ) * (((I : ℝ) - 1) * (J - M ^ 2) - (1 - M) ^ 2) := by ring
      nlinarith
    have hIM_nn : 0 ≤ (I : ℝ) * M - 1 := by
      have := (div_le_iff₀ hI_pos).mp hM_ge_inv
      linarith
    have hsqrt_ge : (I : ℝ) * M - 1 ≤ Real.sqrt (((I : ℝ) * J - 1) * ((I : ℝ) - 1)) := by
      calc
        (I : ℝ) * M - 1 = Real.sqrt (((I : ℝ) * M - 1) ^ 2) := (Real.sqrt_sq hIM_nn).symm
        _ ≤ Real.sqrt (((I : ℝ) * J - 1) * ((I : ℝ) - 1)) := Real.sqrt_le_sqrt hsq_le
    dsimp only [diversityMmax]
    rw [le_div_iff₀ hI_pos]
    linarith

private lemma diversitySmin_antitone {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (h12 : M₁ ≤ M₂) (hM₂ : M₂ ≤ 1) :
    diversitySmin M₂ ≤ diversitySmin M₁ := by
  have hM₂_pos : 0 < M₂ := hM₁.trans_le h12
  let q₁ : ℕ := ⌊1 / M₁⌋₊
  let r₁ : ℝ := 1 - (q₁ : ℝ) * M₁
  have hq₁_le : (q₁ : ℝ) ≤ 1 / M₁ := Nat.floor_le (by positivity)
  have hq₁_lt : 1 / M₁ < (q₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr₁0 : 0 ≤ r₁ := sub_nonneg.mpr ((le_div_iff₀ hM₁).mp hq₁_le)
  have hr₁M : r₁ < M₁ := by
    dsimp only [r₁]
    nlinarith [(div_lt_iff₀ hM₁).mp hq₁_lt]
  have hs₁ : (q₁ : ℝ) * M₁ + r₁ = 1 := by dsimp only [r₁]; ring
  let q₂ : ℕ := ⌊1 / M₂⌋₊
  let r₂ : ℝ := 1 - (q₂ : ℝ) * M₂
  have hq₂_le : (q₂ : ℝ) ≤ 1 / M₂ := Nat.floor_le (by positivity)
  have hq₂_lt : 1 / M₂ < (q₂ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr₂0 : 0 ≤ r₂ := sub_nonneg.mpr ((le_div_iff₀ hM₂_pos).mp hq₂_le)
  have hr₂M : r₂ < M₂ := by
    dsimp only [r₂]
    nlinarith [(div_lt_iff₀ hM₂_pos).mp hq₂_lt]
  have hs₂ : (q₂ : ℝ) * M₂ + r₂ = 1 := by dsimp only [r₂]; ring
  let v : Fin (q₁ + 1) → ℝ := fun i => if i.val < q₁ then M₁ else r₁
  have hv_sum : ∑ i : Fin (q₁ + 1), v i = (q₂ : ℝ) * M₂ + r₂ := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin q₁, v i.castSucc = (q₁ : ℝ) * M₁ := by
      simp [v, Finset.sum_const, nsmul_eq_mul]
    have hlast : v (Fin.last q₁) = r₁ := by simp [v]
    rw [hinit, hlast, hs₁, hs₂]
  have hv_mem (i : Fin (q₁ + 1)) (_ : i ∈ (Finset.univ : Finset (Fin (q₁ + 1)))) :
      v i ∈ Set.Icc 0 M₂ := by
    dsimp only [v]
    split_ifs
    · exact ⟨hM₁.le, h12⟩
    · exact ⟨hr₁0, hr₁M.le.trans h12⟩
  have hconv : ConvexOn ℝ (Set.Icc 0 M₂) (fun y : ℝ => y * Real.log y) :=
    Real.convexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 M₂)
  have hgreedy := hconv.sum_le_mul_add_of_sum_eq (s := Finset.univ) (x := v) (by simp)
    hv_mem ⟨hr₂0, hr₂M.le⟩ hv_sum
  have hv_log_sum : ∑ i : Fin (q₁ + 1), v i * Real.log (v i) =
      (q₁ : ℝ) * (M₁ * Real.log M₁) + r₁ * Real.log r₁ := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin q₁, v i.castSucc * Real.log (v i.castSucc) =
        (q₁ : ℝ) * (M₁ * Real.log M₁) := by
      simp [v, Finset.sum_const, nsmul_eq_mul]
    have hlast : v (Fin.last q₁) * Real.log (v (Fin.last q₁)) = r₁ * Real.log r₁ := by simp [v]
    rw [hinit, hlast]
  rw [hv_log_sum] at hgreedy
  rw [diversitySmin_eq_of_mul_add hr₁0 hr₁M hs₁, diversitySmin_eq_of_mul_add hr₂0 hr₂M hs₂]
  simp only [Real.negMulLog_eq_neg]
  have _ := hM₂
  linarith

private lemma diversitySmax_antitone {I : ℕ} (hI : 2 ≤ I) {M₁ M₂ : ℝ}
    (h1 : 1 / (I : ℝ) ≤ M₁) (h12 : M₁ ≤ M₂) (h2 : M₂ ≤ 1) :
    diversitySmax I M₂ ≤ diversitySmax I M₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  have hI' : (2 : ℝ) ≤ I := by exact_mod_cast hI
  have hI_pos : (0 : ℝ) < I := by linarith
  have hIm1 : (0 : ℝ) < (I : ℝ) - 1 := by linarith
  have hM₂_gt : 1 / (I : ℝ) < M₂ := h1.trans_lt hlt
  let θ : ℝ := (M₂ - M₁) / (M₂ - 1 / (I : ℝ))
  have hden_pos : 0 < M₂ - 1 / (I : ℝ) := sub_pos.mpr hM₂_gt
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h12) hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hM₁_comb : M₁ = θ * (1 / (I : ℝ)) + (1 - θ) * M₂ := by
    have hmul : θ * (M₂ - 1 / (I : ℝ)) = M₂ - M₁ := div_mul_cancel₀ _ hden_pos.ne'
    linarith
  have htail_comb : (1 - M₁) / ((I : ℝ) - 1) =
      θ * (1 / (I : ℝ)) + (1 - θ) * ((1 - M₂) / ((I : ℝ) - 1)) := by
    rw [hM₁_comb]
    field_simp [hIm1.ne', hI_pos.ne']
    ring
  have htail_nn : 0 ≤ (1 - M₂) / ((I : ℝ) - 1) := div_nonneg (sub_nonneg.mpr h2) hIm1.le
  have hc1 : θ * Real.negMulLog (1 / (I : ℝ)) + (1 - θ) * Real.negMulLog M₂ ≤
      Real.negMulLog M₁ := by
    rw [hM₁_comb]
    have h := Real.concaveOn_negMulLog.2 (show (0 : ℝ) ≤ 1 / (I : ℝ) by positivity)
      (show (0 : ℝ) ≤ M₂ by linarith [show (0 : ℝ) < 1 / (I : ℝ) by positivity])
      hθ0 h1θ (by ring)
    simpa only [smul_eq_mul] using h
  have hc2 : θ * Real.negMulLog (1 / (I : ℝ)) +
        (1 - θ) * Real.negMulLog ((1 - M₂) / ((I : ℝ) - 1)) ≤
      Real.negMulLog ((1 - M₁) / ((I : ℝ) - 1)) := by
    rw [htail_comb]
    have h := Real.concaveOn_negMulLog.2 (show (0 : ℝ) ≤ 1 / (I : ℝ) by positivity)
      htail_nn hθ0 h1θ (by ring)
    simpa only [smul_eq_mul] using h
  have hmax_unif : diversitySmax I M₂ ≤ (I : ℝ) * Real.negMulLog (1 / (I : ℝ)) := by
    rw [diversitySmax_eq_negMulLog_add hI]
    have h := Real.concaveOn_negMulLog.2
      (show (0 : ℝ) ≤ M₂ by linarith [show (0 : ℝ) < 1 / (I : ℝ) by positivity])
      htail_nn (show (0 : ℝ) ≤ 1 / (I : ℝ) by positivity)
      (show (0 : ℝ) ≤ ((I : ℝ) - 1) / (I : ℝ) by positivity)
      (by field_simp [hI_pos.ne']; ring)
    simp only [smul_eq_mul] at h
    have harg : 1 / (I : ℝ) * M₂ + ((I : ℝ) - 1) / (I : ℝ) * ((1 - M₂) / ((I : ℝ) - 1)) =
        1 / (I : ℝ) := by
      field_simp [hI_pos.ne', hIm1.ne']
      ring
    rw [harg] at h
    have hmul := mul_le_mul_of_nonneg_left h hI_pos.le
    have hlhs : (I : ℝ) * (1 / (I : ℝ) * Real.negMulLog M₂ +
        ((I : ℝ) - 1) / (I : ℝ) * Real.negMulLog ((1 - M₂) / ((I : ℝ) - 1))) =
      Real.negMulLog M₂ + ((I : ℝ) - 1) * Real.negMulLog ((1 - M₂) / ((I : ℝ) - 1)) := by
      field_simp [hI_pos.ne']
    linarith
  rw [diversitySmax_eq_negMulLog_add hI M₁, diversitySmax_eq_negMulLog_add hI M₂]
  have hcomb_bound : θ * ((I : ℝ) * Real.negMulLog (1 / (I : ℝ))) +
      (1 - θ) * (Real.negMulLog M₂ + ((I : ℝ) - 1) * Real.negMulLog ((1 - M₂) / ((I : ℝ) - 1))) ≤
      Real.negMulLog M₁ + ((I : ℝ) - 1) * Real.negMulLog ((1 - M₁) / ((I : ℝ) - 1)) := by
    nlinarith [hc1, hc2, hIm1]
  rw [diversitySmax_eq_negMulLog_add hI M₂] at hmax_unif
  nlinarith

/-- **Theorem 3**: for a probability vector `p` on `I ≥ 2`
cells with at least two nonzero entries and Gini-Simpson index
`H = 1 - ∑ p_i^2`, the Shannon index satisfies
`S_min(M_max(1 - H)) ≤ S ≤ S_max(M_min(1 - H))`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Theorem 3 (`jis-2026-26.1.5-thm-3`). The paper's
hypothesis `0 < H ≤ 1 - 1/I` holds for every such `p` and is
not repeated; `1 - H` is written as `∑ p_i^2`. -/
theorem diversitySmin_diversityMmax_le_shannon_le {I : ℕ} (hI : 2 ≤ I) (p : Fin I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp2 : ∃ i j, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0) :
    diversitySmin (diversityMmax I (∑ i, p i ^ 2)) ≤ -∑ i, p i * Real.log (p i) ∧
      -∑ i, p i * Real.log (p i) ≤ diversitySmax I (diversityMmin (∑ i, p i ^ 2)) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ p ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let M : ℝ := p k
  have hM : IsGreatest (Set.range p) M :=
    ⟨⟨k, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hk i (Finset.mem_univ i)⟩
  have hprop1 := max_entry_bounds hI p hp0 hp1 hp2 M hM
  have hprop2 := diversitySmin_le_shannon_le_diversitySmax hI p hp0 hp1 hp2 M hM
  let J : ℝ := ∑ i, p i ^ 2
  have hI' : (2 : ℝ) ≤ I := by exact_mod_cast hI
  have hI_pos : (0 : ℝ) < I := by linarith
  have ⟨hJ_ge, hJ_lt⟩ := prob_sum_sq_bounds hI p hp0 hp1 hp2
  have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_ge
  have hM_pos : 0 < M := by
    obtain ⟨i₀, _, _, hi0, _⟩ := hp2
    exact (lt_of_le_of_ne (hp0 i₀) hi0.symm).trans_le (hM.2 (Set.mem_range_self i₀))
  have hM_le_one : M ≤ 1 := by
    obtain ⟨k, hk⟩ := hM.1
    rw [← hk, ← hp1]
    exact Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ k)
  have hMmax_le_one : diversityMmax I J ≤ 1 := by
    dsimp only [diversityMmax]
    rw [div_le_one hI_pos]
    have hsq : ((I : ℝ) * J - 1) * ((I : ℝ) - 1) ≤ ((I : ℝ) - 1) ^ 2 := by nlinarith
    have hrt : Real.sqrt (((I : ℝ) * J - 1) * ((I : ℝ) - 1)) ≤ (I : ℝ) - 1 :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hMmin_ge_inv : 1 / (I : ℝ) ≤ diversityMmin J := by
    dsimp only [diversityMmin]
    have hK_le_I : (⌈J⁻¹⌉ : ℝ) ≤ (I : ℝ) := by
      have hinv_le : J⁻¹ ≤ (I : ℝ) := by
        rw [inv_le_comm₀ hJ_pos hI_pos]
        simpa only [one_div] using hJ_ge
      have hz : ⌈J⁻¹⌉ ≤ (I : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hinv_le)
      exact_mod_cast hz
    have hK_pos : (0 : ℝ) < (⌈J⁻¹⌉ : ℝ) := by
      have : (1 : ℝ) < J⁻¹ := (one_lt_inv₀ hJ_pos).mpr hJ_lt
      have : (1 : ℤ) < ⌈J⁻¹⌉ := Int.lt_ceil.mpr (by exact_mod_cast this)
      have : (1 : ℝ) < (⌈J⁻¹⌉ : ℝ) := by exact_mod_cast this
      linarith
    calc
      1 / (I : ℝ) ≤ 1 / (⌈J⁻¹⌉ : ℝ) := one_div_le_one_div_of_le hK_pos hK_le_I
      _ ≤ (1 + Real.sqrt (((⌈J⁻¹⌉ : ℝ) * J - 1) / ((⌈J⁻¹⌉ : ℝ) - 1))) / (⌈J⁻¹⌉ : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (((⌈J⁻¹⌉ : ℝ) * J - 1) /
          ((⌈J⁻¹⌉ : ℝ) - 1))]) hK_pos.le
  constructor
  · exact (diversitySmin_antitone hM_pos hprop1.2 hMmax_le_one).trans hprop2.1
  · exact hprop2.2.trans (diversitySmax_antitone hI hMmin_ge_inv hprop1.1 hM_le_one)

end MathlibExt.Probability.DiversityStatisticsWanted
