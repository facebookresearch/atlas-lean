/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The load-balancing loss of experts can be smaller with idle experts

In a mixture of experts, a router gives each of $T \ge 1$ tokens a probability $p_t(i)$ for each of
$N$ experts, and the token goes to one expert $r(t)$. Let $f_i$ be the share of the tokens sent to
expert $i$ and $P_i = \frac1T \sum_t p_t(i)$ the mean probability of expert $i$. The load-balancing
loss is $L = N \sum_i f_i P_i$. At every balanced routing, $f_i = 1/N$ for every $i$, the loss is
$1$, whatever the router probabilities with sum $1$ for every token. For nonnegative router
probabilities with sum $1$ for every token, when each token goes to an expert of largest
probability, the loss is at least $1/N$, and it can be $N / ((N - d)(d + 1))$, with each tie going
to the token's own expert, at a routing in which $d$ of the $N$ experts get no token.

* `balanceLoss`: the loss $L = N \sum_i f_i P_i$, with Lean's convention $x/0 = 0$ for $T = 0$.
* `balanceLoss_eq_one`: for $T \ge 1$ tokens and router probabilities with sum $1$ for every token,
  every routing with $f_i = 1/N$ for every expert has loss $1$.
* `exists_balanceLoss_idle`: with $N = d + k$ experts, $d \ge 0$ of them idle and $k \ge 1$ active,
  and $m \ge 1$ tokens for each active expert, some router probabilities, with each token going to
  an expert of largest probability and ties to its own expert, send no token to the $d$ idle
  experts, $m$ tokens to each active expert, and have loss $N / ((N - d)(d + 1))$.
* `inv_card_le_sum_sq_le_balanceLoss`: for $T \ge 1$ tokens, nonnegative router probabilities with
  sum $1$ for every token, and a routing of every token to an expert of largest probability, the
  loss is at least $\sum_i f_i^2$, which is at least $1/N$.

**Reading.** With $64$ experts, $31$ idle and the $33$ others with equal shares, some router
probabilities give the loss $2/33$, against $1$ at every balanced routing.

## References

* W. Fedus, B. Zoph and N. Shazeer, *Switch Transformers: Scaling to Trillion Parameter Models with
  Simple and Efficient Sparsity*, Journal of Machine Learning Research 23, 2022.
-/

@[expose] public section

namespace Cslib.MachineLearning.BalanceLoss

open Finset

/-- **The load-balancing loss of a routing.** For finitely many tokens $t$ and experts $i$, router
weights $p_t(i)$ and a routing $r$ that sends each token to one expert, let $f_i$ be the share of
the tokens sent to expert $i$ and $P_i = \frac1T \sum_t p_t(i)$, where $T$ is the number of tokens.
The loss is $L = N \sum_i f_i P_i$, where $N$ is the number of experts. For $T = 0$, every $f_i$ and
$P_i$ is $0$ by Lean's convention $x/0 = 0$.

Source: the auxiliary loss of W. Fedus, B. Zoph and N. Shazeer, *Switch Transformers: Scaling to
Trillion Parameter Models with Simple and Efficient Sparsity*, Journal of Machine Learning Research
23, 2022, in substance (the form $N \sum_i f_i P_i$); written here as notation. -/
noncomputable def balanceLoss {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : τ → ι → ℝ) (r : τ → ι) : ℝ :=
  Fintype.card ι * ∑ j, ((#{t | r t = j} : ℝ) / Fintype.card τ) *
    ((∑ t, p t j) / Fintype.card τ)

variable {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]

/-- **For $T \ge 1$ tokens and router probabilities with sum $1$ for every token, every balanced
routing has loss $1$.** For a nonempty finite set of tokens, finitely many experts, router weights
$p_t(i)$ with $\sum_i p_t(i) = 1$ for every token $t$, and a routing with share $f_i = 1/N$ for
every expert $i$, the loss is $1$.

Source: derived here. -/
theorem balanceLoss_eq_one [Nonempty τ] {p : τ → ι → ℝ} (hp1 : ∀ t, ∑ j, p t j = 1)
    {r : τ → ι} (hbal : ∀ j, (#{t | r t = j} : ℝ) / Fintype.card τ = 1 / Fintype.card ι) :
    balanceLoss p r = 1 := by
  have hT : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  obtain ⟨t₀⟩ := (inferInstance : Nonempty τ)
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp1 t₀
    simp at this
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold balanceLoss
  simp only [hbal]
  rw [← mul_sum, ← sum_div, sum_comm]
  simp only [hp1, sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- **For $T\ge1$ tokens, nonnegative router probabilities summing to $1$ per token and routing each
token to an expert of greatest probability, the loss is at least $\sum_i f_i^2\ge1/N$.** For a
nonempty finite set of tokens, finitely many experts, router probabilities $p_t(i) \ge 0$ with
$\sum_i p_t(i) = 1$ for every token $t$, and a routing $r$ with $p_t(i) \le p_t(r(t))$ for every
token $t$ and expert $i$, the shares satisfy $1/N \le \sum_i f_i^2$, and $\sum_i f_i^2$ is at most
the loss.

Source: derived here; the first inequality is Mathlib's bound on the square of a
sum. -/
theorem inv_card_le_sum_sq_le_balanceLoss [Nonempty τ] {p : τ → ι → ℝ}
    (hp0 : ∀ t j, 0 ≤ p t j) (hp1 : ∀ t, ∑ j, p t j = 1) {r : τ → ι}
    (hr : ∀ t j, p t j ≤ p t (r t)) :
    1 / Fintype.card ι ≤ ∑ j, ((#{t | r t = j} : ℝ) / Fintype.card τ) ^ 2 ∧
      ∑ j, ((#{t | r t = j} : ℝ) / Fintype.card τ) ^ 2 ≤ balanceLoss p r := by
  have hT : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  obtain ⟨t₀⟩ := (inferInstance : Nonempty τ)
  have hι : Nonempty ι := ⟨r t₀⟩
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set T : ℝ := (Fintype.card τ : ℝ) with hTdef
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set c : ι → ℝ := fun i => (#{t | r t = i} : ℝ) with hcdef
  -- the routed probability is at least `1 / N`
  have hroute : ∀ t, 1 / N ≤ p t (r t) := fun t => by
    have h : ∑ i, p t i ≤ ∑ _i : ι, p t (r t) := sum_le_sum fun i _ => hr t i
    rw [hp1, sum_const, card_univ, nsmul_eq_mul] at h
    rw [div_le_iff₀ hN]
    linarith
  -- each mean probability is at least the share over `N`
  have hP : ∀ i, c i / N ≤ ∑ t, p t i := fun i => by
    calc c i / N = ∑ t with r t = i, 1 / N := by
          rw [sum_const, nsmul_eq_mul, hcdef]
          ring
      _ ≤ ∑ t with r t = i, p t i := sum_le_sum fun t ht => by
          rw [(mem_filter.1 ht).2.symm]; exact hroute t
      _ ≤ ∑ t, p t i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun t _ _ => hp0 t i
  -- the shares sum to one
  have hsum : ∑ i, c i / T = 1 := by
    rw [← sum_div, div_eq_one_iff_eq hT.ne']
    simp only [hcdef]
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun t _ => mem_univ (r t))]
    simp [hTdef]
  refine ⟨?_, ?_⟩
  · have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => c i / T)
    rw [hsum, card_univ] at h
    rw [div_le_iff₀ hN]
    linarith
  · unfold balanceLoss
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hc0 : 0 ≤ c i / T := div_nonneg (Nat.cast_nonneg _) hT.le
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hP i) hT.le) hc0
    calc (c i / T) ^ 2 = N * (c i / T * (c i / N / T)) := by field_simp
      _ ≤ N * (c i / T * ((∑ t, p t i) / T)) := mul_le_mul_of_nonneg_left this hN.le

/-- **With $N = d + k$ experts, $d \ge 0$ of them idle and $k \ge 1$ active, and $m \ge 1$ tokens
for each active expert, some router probabilities, each token going to an expert of largest
probability with ties to its own expert, give the loss $N/((N - d)(d + 1))$ with no token for the
idle experts.** With the experts split into $d$ idle experts and $k \ge 1$ active ones, and $T = mk$
tokens, $m$ for each active expert, there are router weights $p_t(i) \ge 0$ with sum $1$ for every
token and a routing $r$ such that each token goes to an expert of largest weight, each token gives
weight $1/(d + 1)$ to its own expert $r(t)$ and to each of the $d$ idle experts, so that the ties go
to its own expert, no token goes to an idle expert, each active expert gets $m$ tokens, and the loss
is $(d + k)/(k(d + 1))$. For $d = 0$ the loss is $1$.

Source: derived here. -/
theorem exists_balanceLoss_idle (d : ℕ) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ (p : Fin m × Fin k → Fin d ⊕ Fin k → ℝ) (r : Fin m × Fin k → Fin d ⊕ Fin k),
      (∀ t j, 0 ≤ p t j) ∧ (∀ t, ∑ j, p t j = 1) ∧ (∀ t j, p t j ≤ p t (r t)) ∧
      (∀ t, p t (r t) = 1 / (d + 1)) ∧ (∀ t j, p t (Sum.inl j) = 1 / (d + 1)) ∧
      (∀ t j, r t ≠ Sum.inl j) ∧ (∀ b, #{t | r t = Sum.inr b} = m) ∧
      balanceLoss p r = (d + k) / (k * (d + 1)) := by
  -- each token gives `1 / (d + 1)` to every idle expert and to its own active expert
  let p : Fin m × Fin k → Fin d ⊕ Fin k → ℝ := fun t i =>
    Sum.elim (fun _ => 1 / (d + 1)) (fun b => if b = t.2 then 1 / (d + 1) else 0) i
  let r : Fin m × Fin k → Fin d ⊕ Fin k := fun t => Sum.inr t.2
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hcount : ∀ b, #{t | r t = Sum.inr b} = m := fun b => by
    have : (univ.filter fun t : Fin m × Fin k => r t = Sum.inr b) = univ ×ˢ {b} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, r,
        Sum.inr.injEq]
    rw [this, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one]
  have hcount0 : ∀ i, #{t | r t = Sum.inl i} = 0 := fun i => by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t _
    simp [r]
  have hsumb : ∀ b, ∑ t, p t (Sum.inr b) = m / (d + 1) := fun b => by
    simp only [p, Sum.elim_inr, Fintype.sum_prod_type, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨p, r, fun t i => ?_, fun t => ?_, fun t i => ?_, fun t => by simp [p, r],
    fun t i => rfl, fun t i => Sum.inr_ne_inl, hcount, ?_⟩
  · rcases i with i | b
    · exact (one_div_pos.2 hd).le
    · simp only [p, Sum.elim_inr]
      split_ifs
      · exact (one_div_pos.2 hd).le
      · exact le_rfl
  · rw [Fintype.sum_sum_type]
    simp only [p, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
    field_simp
  · rcases i with i | b
    · simp [p, r]
    · simp only [p, r, Sum.elim_inr, ite_true]
      split_ifs
      · exact le_rfl
      · exact (one_div_pos.2 hd).le
  · unfold balanceLoss
    rw [Fintype.sum_sum_type]
    simp only [hcount0, hcount, hsumb, Nat.cast_zero, zero_div, zero_mul, sum_const_zero,
      zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_sum,
      Fintype.card_prod]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    push_cast
    field_simp

end Cslib.MachineLearning.BalanceLoss
