/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareMaximinShare
import Mathlib.Tactic
import MathlibExt.GameTheory.FairDivision.MaximinShareProportional

/-!
# The maximin share guarantee of maximum Nash welfare is tight

For a nonempty finite set of `n` agents with nonnegative additive valuations over a finite set of
goods, `MaxNashWelfareMaximinShare` proves that every maximum Nash welfare allocation gives every
agent at least a `2 / (1 + √(4n - 3))` fraction of her maximin share. This module proves that no
larger fraction is guaranteed, so no constant fraction is, and bundles both directions into one
theorem.

## Main results

* `isMaxNashWelfare_maximinShare_bound_tight`: the tightness.
* `isMaxNashWelfare_maximinShare_guarantee_tight`: the lower bound
  `mul_maximinShare_le_value_of_isMaxNashWelfare` together with the tightness.

## Implementation notes

The tightness is witnessed by explicit instances with two goods per agent.

## References

* [I. Caragiannis et al., *The Unreasonable Fairness of Maximum Nash Welfare*
  (Theorem 4.1)][caragiannis2019unreasonable]
-/

public section

set_option autoImplicit false

open Finset

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-! ### Helpers -/

-- `1 + ∑ f ≤ ∏ (1 + f)` for nonnegative `f`.
private theorem one_add_sum_le_prod_one_add_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : 1 + ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 + f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb]
    have hfb : 0 ≤ f b := hf b (Finset.mem_insert_self b s)
    have hs : 0 ≤ ∑ a ∈ s, f a :=
      Finset.sum_nonneg fun a ha => hf a (Finset.mem_insert_of_mem ha)
    have ih' := ih fun a ha => hf a (Finset.mem_insert_of_mem ha)
    nlinarith

/-! ### The instances -/

-- The valuations of the instances on the goods `(a, k)`: agent `0` values `(0, 0)` at `1`,
-- `(0, 1)` at `0` and, for `a ≠ 0`, `(a, 0)` at `y` and `(a, 1)` at `z`; an agent `i ≠ 0` values
-- `(i, 0)` at `1`, `(i, 1)` at `β` and every other good at `0`.
private noncomputable def tightPairValuation (n : ℕ) [NeZero n] (β y z : ℝ) (i : Fin n)
    (x : Fin n × Fin 2) : ℝ :=
  if i = 0 then (if x.1 = 0 then (if x.2 = 0 then 1 else 0) else (if x.2 = 0 then y else z))
  else if x.1 = i then (if x.2 = 0 then 1 else β) else 0

-- The same valuations on the goods `Fin (n * 2)`, numbered by `finProdFinEquiv`.
private noncomputable def tightValuation (n : ℕ) [NeZero n] (β y z : ℝ) (i : Fin n)
    (g : Fin (n * 2)) : ℝ :=
  tightPairValuation n β y z i (finProdFinEquiv.symm g)

-- A bundle's value, summed over the goods `(a, k)`.
private theorem bundleValue_tightValuation (n : ℕ) [NeZero n] (β y z : ℝ)
    (A : Fin (n * 2) → Fin n) (i j : Fin n) :
    bundleValue (tightValuation n β y z) i (bundle A j) =
      ∑ a, ∑ k, if A (finProdFinEquiv (a, k)) = j then tightPairValuation n β y z i (a, k)
        else 0 := by
  unfold bundleValue bundle
  rw [Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [tightValuation, Equiv.symm_apply_apply]

-- The value of an agent `a ≠ 0`.
private theorem value_tightValuation_of_ne_zero (n : ℕ) [NeZero n] (β y z : ℝ)
    (A : Fin (n * 2) → Fin n) {a : Fin n} (ha : a ≠ 0) :
    value (tightValuation n β y z) A a =
      (if A (finProdFinEquiv (a, 0)) = a then 1 else 0) +
        (if A (finProdFinEquiv (a, 1)) = a then β else 0) := by
  unfold value
  rw [bundleValue_tightValuation, Finset.sum_eq_single a]
  · simp [Fin.sum_univ_two, tightPairValuation, ha]
  · intro b _ hb
    simp [tightPairValuation, ha, hb]
  · simp

-- The value of agent `0` is at most `1` plus her value of the goods of the other agents' pairs.
private theorem value_tightValuation_zero_le (n : ℕ) [NeZero n] (β y z : ℝ)
    (A : Fin (n * 2) → Fin n) :
    value (tightValuation n β y z) A 0 ≤
      1 + ∑ a ∈ univ.erase 0, ((if A (finProdFinEquiv (a, 0)) = 0 then y else 0) +
        (if A (finProdFinEquiv (a, 1)) = 0 then z else 0)) := by
  unfold value
  rw [bundleValue_tightValuation, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
  · simp only [Fin.sum_univ_two, tightPairValuation, ite_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ite_false, ite_self, add_zero]
    split_ifs <;> norm_num
  · have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    simp [Fin.sum_univ_two, tightPairValuation, ha0]

-- The case check for the pair of an agent `a ≠ 0`, whose goods are held by `b₀` and `b₁`.
private theorem pair_bound {n : ℕ} [NeZero n] {β y z : ℝ} (hβ : 0 < β) (hzβ : z < β)
    (hyβ : y * β < 1) {a b₀ b₁ : Fin n} (ha : a ≠ 0) :
    (1 + ((if b₀ = 0 then y else 0) + (if b₁ = 0 then z else 0))) *
        ((if b₀ = a then 1 else 0) + (if b₁ = a then β else 0)) ≤ 1 + β ∧
      (0 < (if b₀ = 0 then y else 0) + (if b₁ = 0 then z else 0) →
        (1 + ((if b₀ = 0 then y else 0) + (if b₁ = 0 then z else 0))) *
          ((if b₀ = a then 1 else 0) + (if b₁ = a then β else 0)) < 1 + β) := by
  split_ifs <;> first
    | (exfalso; subst_vars; exact ha rfl)
    | exact ⟨by nlinarith, fun hc => by nlinarith⟩

-- Every maximum Nash welfare allocation gives agent `0` value at most `1`.
private theorem value_zero_le_one_of_isMaxNashWelfare {n : ℕ} [NeZero n] {β y z : ℝ}
    (hβ : 0 < β) (hy : 0 ≤ y) (hz : 0 ≤ z) (hzβ : z < β) (hyβ : y * β < 1)
    {A : Fin (n * 2) → Fin n} (hA : IsMaxNashWelfare (tightValuation n β y z) A) :
    value (tightValuation n β y z) A 0 ≤ 1 := by
  set v := tightValuation n β y z with hv
  -- The allocation giving each pair to its agent.
  set A₀ : Fin (n * 2) → Fin n := fun g => (finProdFinEquiv.symm g).1 with hA₀
  have hA₀e : ∀ a k, A₀ (finProdFinEquiv (a, k)) = a := fun a k => by
    simp only [hA₀, Equiv.symm_apply_apply]
  have hA₀0 : value v A₀ 0 = 1 := by
    unfold value
    rw [bundleValue_tightValuation, Finset.sum_eq_single 0]
    · simp [tightPairValuation, hA₀e]
    · intro b _ hb
      simp [hA₀e, hb]
    · simp
  have hA₀a : ∀ a, a ≠ 0 → value v A₀ a = 1 + β := fun a ha => by
    rw [value_tightValuation_of_ne_zero n β y z A₀ ha]
    simp [hA₀e]
  have hpos₀ : ∀ i, 0 < value v A₀ i := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hA₀0]
      exact one_pos
    · rw [hA₀a i hi]
      linarith
  -- Every agent has positive value under `A`.
  have hu₀ : positiveAgents v A₀ = univ := by
    ext i
    simp [mem_positiveAgents, hpos₀ i]
  have huA : positiveAgents v A = univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    simpa [hu₀] using (hA A₀).1
  have hposA : ∀ i, 0 < value v A i := fun i =>
    (mem_positiveAgents v A i).mp (huA ▸ Finset.mem_univ i)
  have hwel : nashWelfare v A₀ ≤ nashWelfare v A := by
    rw [← positiveWelfare_eq_nashWelfare v A₀ hpos₀,
      ← positiveWelfare_eq_nashWelfare v A hposA]
    exact (hA A₀).2 (by rw [hu₀, huA])
  -- The gains of agent `0` from the other agents' pairs.
  set c : Fin n → ℝ := fun a => (if A (finProdFinEquiv (a, 0)) = 0 then y else 0) +
    (if A (finProdFinEquiv (a, 1)) = 0 then z else 0) with hc
  have hc0 : ∀ a, 0 ≤ c a := fun a => by
    simp only [hc]
    split_ifs <;> linarith
  have hpair : ∀ a ∈ univ.erase (0 : Fin n),
      (1 + c a) * value v A a ≤ 1 + β ∧ (0 < c a → (1 + c a) * value v A a < 1 + β) := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    rw [value_tightValuation_of_ne_zero n β y z A ha0]
    exact pair_bound hβ hzβ hyβ ha0
  have hcz : ∀ a ∈ univ.erase (0 : Fin n), c a = 0 := by
    intro a₀ ha₀
    by_contra hca₀
    have hlt₀ : 0 < c a₀ := lt_of_le_of_ne (hc0 a₀) (Ne.symm hca₀)
    have hprod0 : 0 ≤ ∏ a ∈ univ.erase (0 : Fin n), value v A a :=
      Finset.prod_nonneg fun a _ => (hposA a).le
    have h1 : nashWelfare v A ≤ ∏ a ∈ univ.erase (0 : Fin n), ((1 + c a) * value v A a) := by
      unfold nashWelfare
      rw [← Finset.mul_prod_erase univ (value v A) (Finset.mem_univ 0), Finset.prod_mul_distrib]
      calc value v A 0 * ∏ a ∈ univ.erase 0, value v A a
          ≤ (1 + ∑ a ∈ univ.erase 0, c a) * ∏ a ∈ univ.erase 0, value v A a :=
            mul_le_mul_of_nonneg_right (value_tightValuation_zero_le n β y z A) hprod0
        _ ≤ (∏ a ∈ univ.erase 0, (1 + c a)) * ∏ a ∈ univ.erase 0, value v A a :=
            mul_le_mul_of_nonneg_right
              (one_add_sum_le_prod_one_add_of_nonneg _ fun a _ => hc0 a) hprod0
    have h2 : ∏ a ∈ univ.erase (0 : Fin n), ((1 + c a) * value v A a) <
        ∏ _a ∈ univ.erase (0 : Fin n), (1 + β) :=
      Finset.prod_lt_prod₀ (fun a _ => mul_pos (by linarith [hc0 a]) (hposA a))
        (fun a ha => (hpair a ha).1) ⟨a₀, ha₀, (hpair a₀ ha₀).2 hlt₀⟩
    have h3 : nashWelfare v A₀ = ∏ _a ∈ univ.erase (0 : Fin n), (1 + β) := by
      unfold nashWelfare
      rw [← Finset.mul_prod_erase univ (value v A₀) (Finset.mem_univ 0), hA₀0, one_mul]
      exact Finset.prod_congr rfl fun a ha => hA₀a a (Finset.ne_of_mem_erase ha)
    linarith
  calc value v A 0 ≤ 1 + ∑ a ∈ univ.erase 0, c a := value_tightValuation_zero_le n β y z A
    _ = 1 := by rw [Finset.sum_eq_zero hcz, add_zero]

-- Agent `0`'s maximin share is at least `y` when `y ≤ 1 + (n - 1) z`.
private theorem le_maximinShare_tightValuation {n : ℕ} [NeZero n] {β y z : ℝ}
    (hyz : y ≤ 1 + ((n : ℝ) - 1) * z) :
    y ≤ maximinShare (tightValuation n β y z) 0 := by
  -- Agent `0`'s partition into the singletons `{(a, 0)}`, `a ≠ 0`, and the rest.
  set P : Fin (n * 2) → Fin n := fun g =>
    if (finProdFinEquiv.symm g).2 = 0 then (finProdFinEquiv.symm g).1 else 0 with hP
  have hPe : ∀ a k, P (finProdFinEquiv (a, k)) = if k = 0 then a else 0 := fun a k => by
    simp only [hP, Equiv.symm_apply_apply]
  obtain ⟨j, hj⟩ := exists_le_maximinShare (tightValuation n β y z) 0 P
  refine le_trans ?_ hj
  rw [bundleValue_tightValuation]
  simp only [hPe, Fin.sum_univ_two, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_true, ite_false]
  by_cases hj0 : j = 0
  · subst hj0
    have hcard : ((univ.erase (0 : Fin n)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub NeZero.one_le, Nat.cast_one]
    rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      ← Finset.add_sum_erase _ (fun a => if (0 : Fin n) = 0 then tightPairValuation n β y z 0
        (a, 1) else 0) (Finset.mem_univ 0)]
    have h1 : ∑ a ∈ univ.erase (0 : Fin n),
        (if a = 0 then tightPairValuation n β y z 0 (a, 0) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [Finset.ne_of_mem_erase ha]
    have h2 : ∑ a ∈ univ.erase (0 : Fin n),
        (if (0 : Fin n) = 0 then tightPairValuation n β y z 0 (a, 1) else 0) =
          ((univ.erase (0 : Fin n)).card : ℝ) * z := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun a ha => by
        simp [tightPairValuation, Finset.ne_of_mem_erase ha]
    rw [h1, h2, hcard]
    simp only [tightPairValuation]
    norm_num
    linarith
  · rw [Finset.sum_eq_single j]
    · simp [tightPairValuation, hj0, Ne.symm hj0]
    · intro b _ hb
      simp [hb, Ne.symm hj0]
    · simp

-- For every number `n ≥ 1` of agents and every `ε > 0`, an instance where every maximum Nash
-- welfare allocation gives agent `0` less than `2 / (1 + √(4n - 3)) + ε` times her maximin share.
private theorem exists_value_lt_mul_maximinShare (n : ℕ) [NeZero n] (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (v : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin n, IsMaxNashWelfare v A →
        ∃ i, value v A i < (2 / (1 + √(4 * (n : ℝ) - 3)) + ε) * maximinShare v i := by
  set s := √(4 * (n : ℝ) - 3) with hs
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hs2 : s ^ 2 = 4 * (n : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  set r := (1 + s) / 2 with hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hrr : r ^ 2 = r + ((n : ℝ) - 1) := by
    rw [hr]
    nlinarith [hs2]
  have hinv : 2 / (1 + s) = 1 / r := by
    rw [hr]
    field_simp
  have hεr : 0 < ε * r := mul_pos hε hr0
  set lam := 2 / (2 + ε * r) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := by
    rw [hlam, div_lt_one (by positivity)]
    linarith
  have hlam' : 1 < lam * (1 + ε * r) := by
    rw [hlam, div_mul_eq_mul_div, one_lt_div (by positivity)]
    linarith
  refine ⟨n * 2, tightValuation n (1 / r) (lam * r) (lam / r), fun i g => ?_, fun A hA => ?_⟩
  · unfold tightValuation tightPairValuation
    split_ifs <;> positivity
  · refine ⟨0, ?_⟩
    have hzβ : lam / r < 1 / r := div_lt_div_of_pos_right hlam1 hr0
    have hyβ : lam * r * (1 / r) < 1 := by
      rw [mul_one_div, mul_div_assoc, div_self hr0.ne', mul_one]
      exact hlam1
    have hyz : lam * r ≤ 1 + ((n : ℝ) - 1) * (lam / r) := by
      have hn1 : ((n : ℝ) - 1) / r = r - 1 := by
        rw [div_eq_iff hr0.ne']
        nlinarith [hrr]
      have : ((n : ℝ) - 1) * (lam / r) = lam * (r - 1) := by
        rw [← hn1]
        ring
      rw [this]
      nlinarith
    have h1 := value_zero_le_one_of_isMaxNashWelfare (by positivity) (by positivity)
      (by positivity) hzβ hyβ hA
    have h2 := le_maximinShare_tightValuation (n := n) (β := 1 / r) hyz
    calc value (tightValuation n (1 / r) (lam * r) (lam / r)) A 0 ≤ 1 := h1
      _ < lam * (1 + ε * r) := hlam'
      _ = (2 / (1 + s) + ε) * (lam * r) := by
        rw [hinv]
        field_simp
      _ ≤ (2 / (1 + s) + ε) * maximinShare (tightValuation n (1 / r) (lam * r) (lam / r)) 0 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Tightness -/

/-- **The maximin share guarantee of maximum Nash welfare is tight.** Let agents have nonnegative
additive valuations, valuing each set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$, let
$\mu_i$ be agent $i$'s maximin share, and let maximum Nash welfare allocations be as in
`IsMaxNashWelfare`. Then:
1. for every number $n \ge 1$ of agents and every $\varepsilon > 0$, there are goods and
   valuations of $n$ agents for which every maximum Nash welfare allocation gives some agent $i$
   less than $\left(\frac{2}{1 + \sqrt{4n - 3}} + \varepsilon\right)\mu_i$;
2. hence, for every constant $c > 0$, there are a number of agents, goods and valuations for
   which every maximum Nash welfare allocation gives some agent $i$ less than $c\,\mu_i$: maximum
   Nash welfare is not $c$-MMS for any constant $c > 0$ independent of $n$.

For the construction witnessing tightness, see the proof of Theorem 4.1 in the source below.

Source's version: the source states 1 for its maximum Nash welfare solution, which first chooses a
largest set of agents that some allocation makes simultaneously positive and then the largest
product of their values. In its instances some allocation gives every agent a positive value,
and then the two rules agree. It states 2 in words.

Source: I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang, *The
unreasonable fairness of maximum Nash welfare*, ACM Transactions on Economics and Computation
7(3) (2019), Article 12, Theorem 4.1 and the proof of its upper bound (the journal version on the
authors' site, the version read); EC 2016. -/
theorem isMaxNashWelfare_maximinShare_bound_tight :
    (∀ (n : ℕ) [NeZero n] (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (v : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
        ∀ A : Fin m → Fin n, IsMaxNashWelfare v A →
          ∃ i, value v A i < (2 / (1 + √(4 * (n : ℝ) - 3)) + ε) * maximinShare v i) ∧
    ∀ c : ℝ, 0 < c → ∃ (n m : ℕ) (v : Fin (n + 1) → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin (n + 1), IsMaxNashWelfare v A →
        ∃ i, value v A i < c * maximinShare v i := by
  refine ⟨fun n _ ε hε => exists_value_lt_mul_maximinShare n ε hε, fun c hc => ?_⟩
  set N := ⌈(4 / c) ^ 2⌉₊ with hN
  obtain ⟨m, v, hv, hAv⟩ := exists_value_lt_mul_maximinShare (N + 1) (c / 2) (by positivity)
  refine ⟨N, m, v, hv, fun A hA => ?_⟩
  obtain ⟨i, hi⟩ := hAv A hA
  refine ⟨i, hi.trans_le (mul_le_mul_of_nonneg_right ?_ (maximinShare_nonneg_of_nonneg hv i))⟩
  have hN' : (4 / c) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hsq : 4 / c ≤ √(4 * ((N + 1 : ℕ) : ℝ) - 3) := by
    rw [Real.le_sqrt' (by positivity)]
    push_cast
    nlinarith
  have hcs : 4 ≤ c * √(4 * ((N + 1 : ℕ) : ℝ) - 3) := by
    have := mul_le_mul_of_nonneg_left hsq hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have h2 : 2 / (1 + √(4 * ((N + 1 : ℕ) : ℝ) - 3)) ≤ c / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sqrt_nonneg (4 * ((N + 1 : ℕ) : ℝ) - 3)]
  linarith

/-! ### The guarantee and its tightness -/

/-- **Maximum Nash welfare gives a tight $\Theta(1/\sqrt{n})$ maximin share guarantee.** Let a
nonempty finite set of $n$ agents have nonnegative additive valuations over a finite set of
goods, valuing each set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$, let $\mu_i$ be agent
$i$'s maximin share for the $n$ agents, and let maximum Nash welfare allocations be as in
`IsMaxNashWelfare`. Then:
1. every maximum Nash welfare allocation $X$ gives every agent $i$ value
   $v_i(X_i) \ge \frac{2}{1 + \sqrt{4n - 3}}\,\mu_i$;
2. the ratio is tight: for every $n \ge 1$ and every $\varepsilon > 0$ there are goods and
   valuations of $n$ agents for which no maximum Nash welfare allocation gives every agent $i$
   at least $\left(\frac{2}{1 + \sqrt{4n - 3}} + \varepsilon\right)\mu_i$;
3. hence maximum Nash welfare is not $c$-MMS for any constant $c > 0$ independent of $n$: for
   every $c > 0$ there are a number of agents, goods and valuations for which every maximum Nash
   welfare allocation gives some agent $i$ less than $c\,\mu_i$.

This bundles the lower bound `mul_maximinShare_le_value_of_isMaxNashWelfare` (1) with the
tightness `isMaxNashWelfare_maximinShare_bound_tight` (2 and 3). The third part, in this strong
form, is derived here from the second.

Source: [I. Caragiannis et al., *The Unreasonable Fairness of Maximum Nash Welfare*
(Theorem 4.1)][caragiannis2019unreasonable]. -/
theorem isMaxNashWelfare_maximinShare_guarantee_tight :
    (∀ {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] [Nonempty ι]
      (v : ι → γ → ℝ), (∀ i g, 0 ≤ v i g) → ∀ A : γ → ι, IsMaxNashWelfare v A →
        ∀ i, 2 / (1 + √(4 * (Fintype.card ι : ℝ) - 3)) * maximinShare v i ≤ value v A i) ∧
    (∀ (n : ℕ) [NeZero n] (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (v : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
        ∀ A : Fin m → Fin n, IsMaxNashWelfare v A →
          ∃ i, value v A i < (2 / (1 + √(4 * (n : ℝ) - 3)) + ε) * maximinShare v i) ∧
    ∀ c : ℝ, 0 < c → ∃ (n m : ℕ) (v : Fin (n + 1) → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin (n + 1), IsMaxNashWelfare v A →
        ∃ i, value v A i < c * maximinShare v i :=
  ⟨fun _ hv _ hA i => mul_maximinShare_le_value_of_isMaxNashWelfare hv hA i,
    isMaxNashWelfare_maximinShare_bound_tight⟩

end MathlibExt.GameTheory.FairDivision.Indivisible
