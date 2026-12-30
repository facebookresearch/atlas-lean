/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.Rejection
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The alias method

For $K \ge 1$, a fair die with $K$ faces and one toss of a coin whose bias depends on the face can
draw from any law on $K$ values: the die picks a cell $i$, which returns $i$ with probability $t_i$
and its alias $a_i$ otherwise. How many cells must use their alias?

* `AliasTable`: the numbers $t_i \in [0, 1]$ and the aliases $a_i$ of the $K$ cells.
* `law_aliasTable_apply`: the sampler of a table gives the value $j$ the probability
  $(t_j + \sum_{i : a_i = j} (1 - t_i))/K$.
* `exists_aliasTable`: every law on $K \ge 1$ values is the law of some table in which at most
  $K - 1$ cells have $t_i < 1$.
* `card_uses_alias_ge`: in every table for a law $p$, the cells that use their alias, with $t_i < 1$
  and $a_i \ne i$, are at least as many as the values with $K p_j < 1$ and at least as many as the
  values with $K p_j > 1$.
* `isLeast_card_uses_alias`: for $K \ge 2$ and the law with masses $(K + 1)/(2K)$ at $0$ and
  $1/(2K)$ elsewhere, the least number of cells that use their alias, with $t_i < 1$ and
  $a_i \ne i$, over all tables, is $K - 1$.

**Reading.** Each law on $K$ values is the uniform average of $K$ laws on at most two points, and
one of these $K$ laws can always be a point mass. The cells that use their alias are at least as
many as the values whose mass is below the average $1/K$, and for some laws every table has at least
$K - 1$ of them.

## References

* A. J. Walker, *An efficient method for generating discrete random variables with general
  distributions*, ACM Transactions on Mathematical Software 3 (1977).
* M. D. Vose, *A linear algorithm for generating random numbers with a given distribution*, IEEE
  Transactions on Software Engineering 17 (1991).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.Sampling

open Cslib.MachineLearning.Sampling

/-- **Alias table on $K$ values.** An alias table on the values $0, \dots, K - 1$ gives each cell
$i$ a real number $t_i \in [0, 1]$ and a value $a_i$, its alias. For $K \ge 1$ it stands for the
sampler that picks a cell $i$ uniformly at random, tosses a coin that shows heads with probability
$t_i$, and returns $i$ on heads and $a_i$ on tails.

Source: the tables of A. J. Walker, *An efficient method for generating discrete random variables
with general distributions*, ACM Transactions on Mathematical Software 3 (1977); written here as a
structure. -/
structure AliasTable (K : ℕ) where
  /-- The probability $t_i$ of heads in cell $i$; heads returns $i$, tails the alias. -/
  keep : Fin K → ℝ
  /-- The alias $a_i$ of cell $i$. -/
  aliasOf : Fin K → Fin K
  keep_nonneg : ∀ i, 0 ≤ keep i
  keep_le_one : ∀ i, keep i ≤ 1

variable {K : ℕ}

/-- **For $K \ge 1$, the sampler of an alias table gives the value $j$ the probability
$(t_j + \sum_{i : a_i = j} (1 - t_i))/K$, where a cell $i$ with $a_i = i$ counts in both terms when
$i = j$.** Let $K \ge 1$ and let an alias table on the values $0, \dots, K - 1$ give each cell $i$ a
number $t_i \in [0, 1]$ and an alias $a_i$. The sampler picks a cell $i$ uniformly at random and
returns $i$ with probability $t_i$ and $a_i$ with probability $1 - t_i$. The probability that it
returns $j$ is
$$\frac{1}{K} \sum_i \bigl([i = j]\, t_i + [a_i = j]\,(1 - t_i)\bigr).$$

Source: the sampler and, in substance, this formula are those of A. J. Walker, *An efficient method
for generating discrete random variables with general distributions*, ACM Transactions on
Mathematical Software 3 (1977). Derived here: the proof. -/
theorem law_aliasTable_apply [NeZero K] (T : AliasTable K) (j : Fin K) :
    (((PMF.uniformFintype (Fin K)).bind fun i ↦
        (coin (ENNReal.ofReal (T.keep i)) (ENNReal.ofReal_le_one.2 (T.keep_le_one i))).map
          fun b ↦ cond b i (T.aliasOf i)) j).toReal =
      (∑ i, ((if i = j then T.keep i else 0) +
        (if T.aliasOf i = j then 1 - T.keep i else 0))) / K := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_fintype,
    Fintype.sum_bool, Bool.cond_true, Bool.cond_false, coin, PMF.ofFintype_apply]
  rw [ENNReal.toReal_sum (fun i _ => ?_), Finset.sum_div]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (1 - ENNReal.ofReal (T.keep i)).toReal = 1 - T.keep i := by
      rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (T.keep_le_one i)) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (T.keep_nonneg i)]
    have hK : ((K : ℝ≥0∞)⁻¹).toReal = (K : ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have e1 : (if j = i then ENNReal.ofReal (T.keep i) else 0).toReal =
        if i = j then T.keep i else 0 := by
      by_cases h : i = j
      · subst h
        simp [ENNReal.toReal_ofReal (T.keep_nonneg _)]
      · simp [h, Ne.symm h]
    have e2 : (if j = T.aliasOf i then 1 - ENNReal.ofReal (T.keep i) else 0).toReal =
        if T.aliasOf i = j then 1 - T.keep i else 0 := by
      by_cases h : T.aliasOf i = j
      · simp [h, h1]
      · simp [h, Ne.symm h]
    rw [ENNReal.toReal_mul, hK, ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
      e1, e2, div_eq_inv_mul]
  · exact ENNReal.mul_ne_top (by simp [NeZero.ne K]) (by split_ifs <;> simp)

-- Vose's pairing: masses `m ≥ 0` on a finite set `s` of `n + 1` cells with total `n + 1` are the
-- masses of a table whose aliases stay in `s`, with at most `n` cells of `s` below `1`.
private lemma exists_table_on (n : ℕ) :
    ∀ (s : Finset (Fin K)) (m : Fin K → ℝ), s.card = n + 1 → (∀ j ∈ s, 0 ≤ m j) →
      ∑ j ∈ s, m j = s.card →
      ∃ (t : Fin K → ℝ) (a : Fin K → Fin K),
        (∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1 ∧ a i ∈ s) ∧
        (∀ j ∈ s, t j + ∑ i ∈ s, (if a i = j then 1 - t i else 0) = m j) ∧
        (s.filter fun i ↦ t i < 1).card ≤ n := by
  induction n with
  | zero =>
    intro s m hs hm hsum
    obtain ⟨j0, rfl⟩ := Finset.card_eq_one.1 hs
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at hsum
    refine ⟨fun _ => 1, id, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [hi]
    · intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      simp [hsum]
    · simp
  | succ n ih =>
    intro s m hs hm hsum
    have hsne : s.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨i, hi, hmi⟩ : ∃ i ∈ s, m i ≤ 1 := by
      by_contra h
      push Not at h
      have h1 : ∑ j ∈ s, (1 : ℝ) < ∑ j ∈ s, m j := Finset.sum_lt_sum_of_nonempty hsne h
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      linarith
    have hse : (s.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j, hj, hji, hmj⟩ : ∃ j ∈ s, j ≠ i ∧ 1 ≤ m j := by
      by_contra h
      push Not at h
      have h1 : ∑ x ∈ s.erase i, m x < ∑ x ∈ s.erase i, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hse fun x hx =>
          h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
      have h2 := Finset.add_sum_erase s m hi
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hi] at h1
      rw [hsum] at h2
      have hc : (((s.card - 1 : ℕ)) : ℝ) = s.card - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      rw [hc] at h1
      linarith
    have hjs : j ∈ s.erase i := Finset.mem_erase.2 ⟨hji, hj⟩
    obtain ⟨t, a, hta, hmass, hcount⟩ := ih (s.erase i) (Function.update m j (m j - (1 - m i)))
      (by rw [Finset.card_erase_of_mem hi]; omega)
      (by
        intro x hx
        by_cases hxj : x = j
        · subst hxj
          rw [Function.update_self]
          linarith [hm i hi]
        · rw [Function.update_of_ne hxj]
          exact hm x (Finset.mem_of_mem_erase hx))
      (by
        rw [Finset.sum_update_of_mem hjs, Finset.sdiff_singleton_eq_erase,
          Finset.card_erase_of_mem hi]
        have h2 := Finset.add_sum_erase s m hi
        have h3 := Finset.add_sum_erase (s.erase i) m hjs
        have hc : (((s.card - 1 : ℕ)) : ℝ) = s.card - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        rw [hc]
        linarith)
    refine ⟨Function.update t i (m i), Function.update a i j, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxi : x = i
      · subst hxi
        simp only [Function.update_self]
        exact ⟨hm x hx, hmi, hj⟩
      · rw [Function.update_of_ne hxi, Function.update_of_ne hxi]
        obtain ⟨h1, h2, h3⟩ := hta x (Finset.mem_erase.2 ⟨hxi, hx⟩)
        exact ⟨h1, h2, Finset.mem_of_mem_erase h3⟩
    · intro y hy
      rw [← Finset.add_sum_erase s _ hi]
      simp only [Function.update_self]
      have hrest : ∑ x ∈ s.erase i, (if Function.update a i j x = y then
          1 - Function.update t i (m i) x else 0) =
          ∑ x ∈ s.erase i, (if a x = y then 1 - t x else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx),
          Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]
      by_cases hyi : y = i
      · subst hyi
        rw [Function.update_self, ite_eq_right hji]
        have hz : ∑ x ∈ s.erase y, (if a x = y then 1 - t x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have := (hta x hx).2.2
          refine ite_eq_right fun hax => ?_
          rw [hax] at this
          exact (Finset.notMem_erase y s) this
        rw [hz]
        ring
      · rw [Function.update_of_ne hyi]
        have hy' : y ∈ s.erase i := Finset.mem_erase.2 ⟨hyi, hy⟩
        have h := hmass y hy'
        by_cases hyj : y = j
        · subst hyj
          rw [Function.update_self] at h
          rw [ite_eq_left rfl]
          linarith
        · rw [Function.update_of_ne hyj] at h
          rw [ite_eq_right (Ne.symm hyj)]
          linarith
    · have hsub : (s.filter fun x ↦ Function.update t i (m i) x < 1) ⊆
          insert i ((s.erase i).filter fun x ↦ t x < 1) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases hxi : x = i
        · exact Or.inl hxi
        · rw [Function.update_of_ne hxi] at hx
          exact Or.inr ⟨Finset.mem_erase.2 ⟨hxi, hx.1⟩, hx.2⟩
      calc (s.filter fun x ↦ Function.update t i (m i) x < 1).card
          ≤ (insert i ((s.erase i).filter fun x ↦ t x < 1)).card := Finset.card_le_card hsub
        _ ≤ ((s.erase i).filter fun x ↦ t x < 1).card + 1 := Finset.card_insert_le _ _
        _ ≤ n + 1 := by omega

/-- **Every law on $K \ge 1$ values is the law of the sampler of an alias table in which at most
$K - 1$ cells have $t_i < 1$.** Let $K \ge 1$ and let $p$ be a probability law on the values
$0, \dots, K - 1$. There is an alias table, with numbers $t_i \in [0, 1]$ and aliases $a_i$, such
that the sampler that picks a cell $i$ uniformly at random and returns $i$ with probability $t_i$
and $a_i$ with probability $1 - t_i$ has the law $p$, and such that at most $K - 1$ cells have
$t_i < 1$.

Source: in substance, the representation of every law on $K$ values as the uniform average of $K$
laws on at most two points is that of A. J. Walker, *An efficient method for generating discrete
random variables with general distributions*, ACM Transactions on Mathematical Software 3 (1977),
and the pairing of a cell of mass at most $1/K$ with a cell of mass at least $1/K$ is that of M. D.
Vose, *A linear algorithm for generating random numbers with a given distribution*, IEEE
Transactions on Software Engineering 17 (1991). The bound $K - 1$ is implicit in this pairing: each
step settles one cell, and the last cell has $t_i = 1$. Derived here: the proof. -/
theorem exists_aliasTable [NeZero K] (p : PMF (Fin K)) :
    ∃ T : AliasTable K,
      ((PMF.uniformFintype (Fin K)).bind fun i ↦
          (coin (ENNReal.ofReal (T.keep i)) (ENNReal.ofReal_le_one.2 (T.keep_le_one i))).map
            fun b ↦ cond b i (T.aliasOf i)) = p ∧
      (Finset.univ.filter fun i ↦ T.keep i < 1).card ≤ K - 1 := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hp1 : ∑ j, (p j).toReal = 1 := by
    have h1 : ∑ j, p j = 1 := by rw [← tsum_fintype (L := .unconditional _), PMF.tsum_coe]
    rw [← ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top p j), h1, ENNReal.toReal_one]
  obtain ⟨t, a, hta, hmass, hcount⟩ := exists_table_on (K - 1) Finset.univ
    (fun j => K * (p j).toReal) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    (fun j _ => by positivity)
    (by rw [← Finset.mul_sum, hp1, mul_one, Finset.card_univ, Fintype.card_fin])
  refine ⟨⟨t, a, fun i => (hta i (Finset.mem_univ i)).1, fun i => (hta i (Finset.mem_univ i)).2.1⟩,
    ?_, hcount⟩
  apply PMF.ext
  intro j
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    law_aliasTable_apply, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have h := hmass j (Finset.mem_univ j)
  simp only [Finset.mem_univ, ↓reduceIte] at h ⊢
  have hKR : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [h]
  field_simp

/-- **In every alias table whose sampler has the law $p$ on $K \ge 1$ values, the number of cells
that use their alias, those with $t_i < 1$ and $a_i \ne i$, is at least the number of values with
$K p_j < 1$ and at least the number of values with $K p_j > 1$.** Let $K \ge 1$, let $p$ be a
probability law on the values $0, \dots, K - 1$, and let an alias table, with numbers
$t_i \in [0, 1]$ and aliases $a_i$, have a sampler of law $p$: it picks a cell $i$ uniformly at
random and returns $i$ with probability $t_i$ and $a_i$ with probability $1 - t_i$. Say that cell
$i$ uses its alias when $t_i < 1$ and $a_i \ne i$; a cell with $a_i = i$ returns $i$ in both cases
and does not use its alias. Then:

1. the cells that use their alias are at least as many as the values $j$ with $K p_j < 1$;
2. the cells that use their alias are at least as many as the values $j$ with $K p_j > 1$.

Source: derived here. -/
theorem card_uses_alias_ge [NeZero K] (p : PMF (Fin K)) (T : AliasTable K)
    (hT : ((PMF.uniformFintype (Fin K)).bind fun i ↦
          (coin (ENNReal.ofReal (T.keep i)) (ENNReal.ofReal_le_one.2 (T.keep_le_one i))).map
            fun b ↦ cond b i (T.aliasOf i)) = p) :
    (Finset.univ.filter fun j : Fin K ↦ K * (p j).toReal < 1).card ≤
        (Finset.univ.filter fun i ↦ T.keep i < 1 ∧ T.aliasOf i ≠ i).card ∧
      (Finset.univ.filter fun j : Fin K ↦ 1 < K * (p j).toReal).card ≤
        (Finset.univ.filter fun i ↦ T.keep i < 1 ∧ T.aliasOf i ≠ i).card := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  set g : Fin K → Fin K → ℝ := fun j i =>
    (if i = j then T.keep i else 0) + (if T.aliasOf i = j then 1 - T.keep i else 0) with hg
  have hmass : ∀ j, K * (p j).toReal = ∑ i, g j i := by
    intro j
    rw [← hT, law_aliasTable_apply, mul_div_cancel₀ _ hK.ne']
  have hg0 : ∀ j i, 0 ≤ g j i := by
    intro j i
    have := T.keep_nonneg i
    have := T.keep_le_one i
    simp only [hg]
    split_ifs <;> linarith
  have hself : ∀ j, g j j ≤ K * (p j).toReal := fun j => by
    rw [hmass]
    exact Finset.single_le_sum (fun i _ => hg0 j i) (Finset.mem_univ j)
  refine ⟨Finset.card_le_card fun j hj => ?_, ?_⟩
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_, ?_⟩
    · by_contra h
      have h1 : T.keep j = 1 := le_antisymm (T.keep_le_one j) (not_lt.1 h)
      have := hself j
      have : 1 ≤ g j j := by
        simp only [hg, ↓reduceIte, h1]
        split_ifs <;> linarith
      linarith [hj.2]
    · intro h
      have := hself j
      have : g j j = 1 := by simp only [hg, ↓reduceIte, h]; ring
      linarith [hj.2]
  · have hex : ∀ j ∈ Finset.univ.filter (fun j : Fin K ↦ 1 < K * (p j).toReal),
        ∃ i, T.aliasOf i = j ∧ i ≠ j ∧ T.keep i < 1 := by
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra h
      push Not at h
      have hrest : ∀ i ∈ Finset.univ.erase j, g j i = 0 := by
        intro i hi
        have hij := Finset.ne_of_mem_erase hi
        simp only [hg, hij, ↓reduceIte, zero_add]
        split_ifs with ha
        · linarith [h i ha hij, T.keep_le_one i]
        · rfl
      have hsum : ∑ i, g j i = g j j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_zero hrest, add_zero]
      have : g j j ≤ 1 := by
        have := T.keep_le_one j
        have := T.keep_nonneg j
        simp only [hg, ↓reduceIte]
        split_ifs <;> linarith
      linarith [hj.2, hmass j]
    choose! f hf using hex
    refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun j hj j' hj' hjj => ?_)
    · obtain ⟨h1, h2, h3⟩ := hf j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨h3, by rw [h1]; exact Ne.symm h2⟩
    · rw [← (hf j hj).1, ← (hf j' hj').1, hjj]

/-- **For $K \ge 2$ and the law with mass $(K + 1)/(2K)$ at $0$ and $1/(2K)$ at every other value,
the least number of cells that use their alias, those with $t_i < 1$ and $a_i \ne i$, over all alias
tables whose sampler has this law, is $K - 1$.** Let $K \ge 2$ and let $p$ be the probability law on
the values $0, \dots, K - 1$ with $p_0 = (K + 1)/(2K)$ and $p_j = 1/(2K)$ for $j \ne 0$. An alias
table gives each cell $i$ a number $t_i \in [0, 1]$ and an alias $a_i$, and its sampler picks a cell
$i$ uniformly at random and returns $i$ with probability $t_i$ and $a_i$ with probability $1 - t_i$.
Say that cell $i$ uses its alias when $t_i < 1$ and $a_i \ne i$. Over all tables whose sampler has
the law $p$, the least number of cells that use their alias is $K - 1$.

Source: derived here. -/
theorem isLeast_card_uses_alias [NeZero K] (hK : 2 ≤ K) (p : PMF (Fin K))
    (hp : ∀ j, (p j).toReal = if j = 0 then ((K : ℝ) + 1) / (2 * K) else 1 / (2 * (K : ℝ))) :
    IsLeast {c | ∃ T : AliasTable K,
      ((PMF.uniformFintype (Fin K)).bind fun i ↦
          (coin (ENNReal.ofReal (T.keep i)) (ENNReal.ofReal_le_one.2 (T.keep_le_one i))).map
            fun b ↦ cond b i (T.aliasOf i)) = p ∧
      c = (Finset.univ.filter fun i ↦ T.keep i < 1 ∧ T.aliasOf i ≠ i).card} (K - 1) := by
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hsmall :
      (Finset.univ.filter fun j : Fin K ↦ K * (p j).toReal < 1) = Finset.univ.erase 0 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true,
      hp]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, not_true_eq_false, iff_false, not_lt]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    · simp only [hj, ↓reduceIte, not_false_eq_true, iff_true]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
  have hcard : (Finset.univ.filter fun j : Fin K ↦ K * (p j).toReal < 1).card = K - 1 := by
    rw [hsmall, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT, hle⟩ := exists_aliasTable p
    refine ⟨T, hT, le_antisymm ?_ ?_⟩
    · rw [← hcard]
      exact (card_uses_alias_ge p T hT).1
    · refine le_trans (Finset.card_le_card fun i hi => ?_) hle
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
  · rintro c ⟨T, hT, rfl⟩
    rw [← hcard]
    exact (card_uses_alias_ge p T hT).1

end Cslib.Algorithms.Lean.Sampling
