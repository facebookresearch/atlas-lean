/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Analysis.MonotonePowerSumInequalities

/-!
# Monotone reweighting of a policy by its action values

Let `A` be a finite set of actions, `p` a probability vector on `A` (a policy at one state) and
`q : A → ℝ` action values, for example those estimated by a search. Reweighting `p` by a positive
nondecreasing function `g` of the action values, `p'(a) = p(a) g(q(a)) / ∑ b, p(b) g(q(b))`,
never decreases the mean action value: `∑ a, p a * q a ≤ ∑ a, p' a * q a`
(`sum_mul_le_sum_reweight_mul`). Equality holds when `q` is constant on the support of `p`, and,
for strictly increasing `g`, only then.

For a policy given by logits `z`, adding a nondecreasing transform `σ` of the action values to the
logits is such a reweighting, with `g = exp ∘ σ`, so the softmax of `z + σ ∘ q` has a mean action
value at least that of the softmax of `z` (`sum_softmax_mul_le_sum_softmax_add_mul`). This is the
improvement step behind acting with the softmax of the prior logits plus a monotone transform of
the searched action values.

## Implementation notes

The inequality is the weighted Chebyshev sum inequality of
`MathlibExt.Analysis.MonotonePowerSumInequalities`, applied with the weights `p` to `q` and
`g ∘ q`, which vary together because `g` is nondecreasing. The equality cases use the double-sum
identity
`2 ((∑ w) (∑ w f h) - (∑ w f) (∑ w h)) = ∑ a, ∑ b, w a w b (f a - f b) (h a - h b)`,
which is private in that module and proved again here.

## References

* I. Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy Improvement by Planning with
  Gumbel*, ICLR 2022 (not read; unverified), as background
-/

@[expose] public section

open Finset Real

namespace Cslib.Algorithms.Lean.MonotonePolicyImprovement

variable {A : Type*} [Fintype A]

-- The double-sum identity behind Chebyshev's sum inequality.
private lemma two_mul_eq_sum_sum (w f h : A → ℝ) :
    2 * ((∑ a, w a) * (∑ a, w a * f a * h a) - (∑ a, w a * f a) * ∑ a, w a * h a) =
      ∑ a, ∑ b, w a * w b * ((f a - f b) * (h a - h b)) := by
  have e : ∀ a b, w a * w b * ((f a - f b) * (h a - h b)) =
      w a * f a * h a * w b - w a * f a * (w b * h b) - w a * h a * (w b * f b) +
        w a * (w b * f b * h b) := fun a b => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- **Monotone reweighting improves the mean action value.** Let $A$ be a finite set of actions,
$\pi$ a probability vector on $A$, $q : A \to \mathbb R$ action values and
$g : \mathbb R \to (0, \infty)$ a nondecreasing function. Let
$$\pi'(a) = \frac{\pi(a)\, g(q(a))}{\sum_{b \in A} \pi(b)\, g(q(b))}$$
be the policy reweighted by $g$ of the action values. Then
$$\sum_{a \in A} \pi(a)\, q(a) \le \sum_{a \in A} \pi'(a)\, q(a).$$
If $q$ is constant on the support of $\pi$, that is, $q(a) = q(b)$ whenever $\pi(a) \ne 0$ and
$\pi(b) \ne 0$, equality holds. If $g$ is strictly increasing, equality holds only then.

Source: derived here. Background: I. Danihelka, A. Guez, J. Schrittwieser and D. Silver,
*Policy Improvement by Planning with Gumbel*, ICLR 2022 (not read; unverified). -/
theorem sum_mul_le_sum_reweight_mul (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (q : A → ℝ) {g : ℝ → ℝ} (hg0 : ∀ x, 0 < g x) (hg : Monotone g) :
    ∑ a, p a * q a ≤ ∑ a, p a * g (q a) / (∑ b, p b * g (q b)) * q a ∧
      ((∀ a b, p a ≠ 0 → p b ≠ 0 → q a = q b) →
        ∑ a, p a * g (q a) / (∑ b, p b * g (q b)) * q a = ∑ a, p a * q a) ∧
      (StrictMono g → ∑ a, p a * g (q a) / (∑ b, p b * g (q b)) * q a = ∑ a, p a * q a →
        ∀ a b, p a ≠ 0 → p b ≠ 0 → q a = q b) := by
  set Z := ∑ b, p b * g (q b) with hZ
  obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < p a := by
    by_contra! h
    have : ∑ a, p a ≤ 0 := Finset.sum_nonpos fun a _ => h a
    linarith
  have hZpos : 0 < Z := Finset.sum_pos' (fun b _ => mul_nonneg (hp0 b) (hg0 _).le)
    ⟨a₀, Finset.mem_univ _, mul_pos ha₀ (hg0 _)⟩
  -- The reweighted mean is `(∑ p g(q) q) / Z`.
  have hmean : ∑ a, p a * g (q a) / Z * q a = (∑ a, p a * q a * g (q a)) / Z := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- The double sum, with the weights `p`, of `(q a - q b) (g (q a) - g (q b))`.
  set D := ∑ a, ∑ b, p a * p b * ((q a - q b) * (g (q a) - g (q b))) with hD
  have hDeq : D = 2 * ((∑ a, p a * q a * g (q a)) - (∑ a, p a * q a) * Z) := by
    rw [hD, ← two_mul_eq_sum_sum p q (fun a => g (q a)), hp1, one_mul]
  have hterm : ∀ a b, 0 ≤ p a * p b * ((q a - q b) * (g (q a) - g (q b))) := by
    intro a b
    refine mul_nonneg (mul_nonneg (hp0 a) (hp0 b)) ?_
    rcases le_total (q a) (q b) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hg h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hg h))
  -- The mean improves iff `D = 0` fails or holds with equality: `Z (mean' - mean) = D / 2`.
  have hdiff : (∑ a, p a * g (q a) / Z * q a - ∑ a, p a * q a) * Z = D / 2 := by
    rw [hmean, hDeq, sub_mul, div_mul_cancel₀ _ hZpos.ne']
    ring
  refine ⟨?_, fun hconst => ?_, fun hstrict heq a b ha hb => ?_⟩
  · -- The weighted Chebyshev sum inequality.
    have hmono : MonovaryOn q (fun a => g (q a)) ↑(Finset.univ : Finset A) :=
      fun i _ j _ hij => (hg.reflect_lt hij).le
    have h := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul hmono
      fun a _ => hp0 a
    rw [hp1, one_mul] at h
    rw [hmean, le_div_iff₀ hZpos]
    linarith
  · have hD0 : D = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      by_cases ha : p a = 0
      · simp [ha]
      by_cases hb : p b = 0
      · simp [hb]
      simp [hconst a b ha hb]
    have := hdiff
    rw [hD0, zero_div] at this
    have h := (mul_eq_zero.1 this).resolve_right hZpos.ne'
    linarith
  · -- Equality forces every term of the double sum to vanish.
    have hD0 : D = 0 := by
      have := hdiff
      rw [heq, sub_self, zero_mul] at this
      linarith
    have hinner : ∀ a, ∑ b, p a * p b * ((q a - q b) * (g (q a) - g (q b))) = 0 :=
      fun a => (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hterm a b).1 hD0 a (Finset.mem_univ a)
    have hab := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm a b).1 (hinner a) b
      (Finset.mem_univ b)
    have hpab : p a * p b ≠ 0 := mul_ne_zero ha hb
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hab).resolve_left hpab) with h | h
    · linarith
    · exact hstrict.injective (by linarith)

/-- **Adding a monotone transform of the action values to the logits improves the mean action
value.** Let $A$ be a finite set of actions, $z : A \to \mathbb R$ logits,
$q : A \to \mathbb R$ action values and $\sigma : \mathbb R \to \mathbb R$ a nondecreasing
function. Write $\mathrm{softmax}(y)(a) = e^{y(a)} / \sum_{b \in A} e^{y(b)}$ for the softmax of
logits $y$. Then
$$\sum_{a \in A} \mathrm{softmax}(z)(a)\, q(a) \le
\sum_{a \in A} \mathrm{softmax}(z + \sigma \circ q)(a)\, q(a),$$
where $(z + \sigma \circ q)(a) = z(a) + \sigma(q(a))$. The softmax of $z + \sigma \circ q$ is the
softmax of $z$ reweighted by $e^{\sigma(q(a))}$. When $A$ is empty, both sums are $0$.

Source: derived here. Background: I. Danihelka, A. Guez, J. Schrittwieser and D. Silver,
*Policy Improvement by Planning with Gumbel*, ICLR 2022 (not read; unverified). -/
theorem sum_softmax_mul_le_sum_softmax_add_mul (z q : A → ℝ) {σ : ℝ → ℝ} (hσ : Monotone σ) :
    ∑ a, softmax z a * q a ≤ ∑ a, softmax (fun a => z a + σ (q a)) a * q a := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp
  have hS := sum_exp_pos z
  have hT : 0 < ∑ b, exp (z b) * exp (σ (q b)) :=
    Finset.sum_pos (fun b _ => mul_pos (exp_pos _) (exp_pos _)) Finset.univ_nonempty
  have hsum : ∑ b, softmax z b * exp (σ (q b)) =
      (∑ b, exp (z b) * exp (σ (q b))) / ∑ j, exp (z j) := by
    simp only [softmax, div_mul_eq_mul_div, ← Finset.sum_div]
  have hrw : ∀ a, softmax (fun a => z a + σ (q a)) a =
      softmax z a * exp (σ (q a)) / ∑ b, softmax z b * exp (σ (q b)) := by
    intro a
    rw [hsum]
    simp only [softmax, exp_add]
    field_simp
  have h := (sum_mul_le_sum_reweight_mul (softmax z) (fun a => (softmax_pos z a).le)
    (sum_softmax z) q (g := fun x => exp (σ x)) (fun _ => exp_pos _)
    (exp_monotone.comp hσ)).1
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
  rw [hrw a]

end Cslib.Algorithms.Lean.MonotonePolicyImprovement
