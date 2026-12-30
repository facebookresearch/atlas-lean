/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A penalty on the squared log-normalizer fixes the free shift of the logits

A model gives logits $z$ to the tokens of a nonempty finite vocabulary, with the softmax law and the
log-normalizer $\log Z(z) = \log \sum_k e^{z_k}$. Adding a constant $c$ to every logit leaves the
softmax and the cross-entropy of every token unchanged, and adds $c$ to $\log Z$. The z-loss
$\alpha (\log Z)^2$, with $\alpha > 0$, is added to the cross-entropy to fix this free shift.

* `zLoss_shift`: for $\alpha > 0$ and a token $y$, among the shifts $c$ of the logits, the
  cross-entropy of $y$ plus the z-loss has the unique minimizer $c = -\log Z(z)$, and every
  minimizer has $\log Z = 0$ and the softmax of $z$.
* `hasFDerivAt_zLoss`: for $\alpha > 0$, the gradient of $\alpha (\log Z)^2$ is $2 \alpha \log Z(z)$
  times the softmax of $z$, and it vanishes exactly when $\log Z(z) = 0$.

**Reading.** At $\log Z = 0$ the largest logit lies in $[-\log V, 0]$ for a vocabulary of $V \ge 1$
tokens, for instance in $[-\log 256000, 0] \subset [-13, 0]$ for $256000$ tokens (tests).

## References

* J. Devlin, R. Zbib, Z. Huang, T. Lamar, R. Schwartz and J. Makhoul, *Fast and robust neural
  network joint models for statistical machine translation*, ACL 2014.
* A. Chowdhery et al., *PaLM: Scaling language modeling with pathways*, Journal of Machine Learning
  Research 24 (2023).
* B. Zoph, I. Bello, S. Kumar, N. Du, Y. Huang, J. Dean, N. Shazeer and W. Fedus, *ST-MoE: Designing
  stable and transferable sparse expert models*, preprint, 2022.
-/

@[expose] public section

namespace Cslib.MachineLearning.ZLoss

open Real Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **For $\alpha > 0$ and a token $y$, among the shifts $c$ of the logits, the cross-entropy of $y$
plus the z-loss has the unique minimizer $c = -\log Z(z)$, and every minimizer has $\log Z = 0$ and
the softmax of $z$.** Let $z$ be logits on a nonempty finite vocabulary, $y$ a token and
$\alpha > 0$, and let $F(c) = -\log \mathrm{softmax}(z + c)_y + \alpha \log Z(z + c)^2$ for real
$c$. Then $F(-\log Z(z)) \le F(c)$ for every $c$, with equality exactly when $c = -\log Z(z)$;
every $c$ that minimizes $F$ gives $\log Z(z + c) = 0$ and
$\mathrm{softmax}(z + c) = \mathrm{softmax}(z)$.

Source: in substance, the z-loss of A. Chowdhery et al., *PaLM: Scaling language modeling with
pathways*, Journal of Machine Learning Research 24 (2023), and the penalty on the squared
log-normalizer of J. Devlin, R. Zbib, Z. Huang, T. Lamar, R. Schwartz and J. Makhoul, *Fast and
robust neural network joint models for statistical machine translation*, ACL 2014. Derived here: the
unique shift. -/
theorem zLoss_shift (z : ι → ℝ) (y : ι) {α : ℝ} (hα : 0 < α) :
    let F := fun c : ℝ => -log (softmax (fun j => z j + c) y) +
      α * logSumExp (fun j => z j + c) ^ 2
    (∀ c, F (-logSumExp z) ≤ F c ∧ (F c = F (-logSumExp z) ↔ c = -logSumExp z)) ∧
      ∀ c, (∀ c', F c ≤ F c') →
        logSumExp (fun j => z j + c) = 0 ∧ softmax (fun j => z j + c) = softmax z := by
  intro F
  -- the cross-entropy does not depend on the shift, and the z-loss is a parabola in it
  have hF : ∀ c, F c = -log (softmax z y) + α * (logSumExp z + c) ^ 2 := fun c => by
    simp only [F, softmax_add_const, logSumExp_add_const]
  have hmin : ∀ c, F (-logSumExp z) ≤ F c ∧ (F c = F (-logSumExp z) ↔ c = -logSumExp z) := by
    intro c
    rw [hF, hF, add_neg_cancel]
    refine ⟨by nlinarith [sq_nonneg (logSumExp z + c)], fun h => ?_,
      fun h => by rw [h, add_neg_cancel]⟩
    have h2 : α * (logSumExp z + c) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 h2).resolve_left hα.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  refine ⟨hmin, fun c hc => ?_⟩
  have hc0 : c = -logSumExp z := ((hmin c).2).1 (le_antisymm (hc _) (hmin c).1)
  refine ⟨by rw [logSumExp_add_const, hc0, add_neg_cancel], funext fun i => softmax_add_const z c i⟩

/-- **For $\alpha > 0$, the gradient of the z-loss $\alpha (\log Z)^2$ is $2 \alpha \log Z(z)$ times
the softmax of $z$, and it vanishes exactly when $\log Z(z) = 0$.** Let $z$ be logits on a nonempty
finite vocabulary and $\alpha > 0$. The map $w \mapsto \alpha \log Z(w)^2$ has at $z$ the derivative
$v \mapsto 2 \alpha \log Z(z) \sum_k v_k \mathrm{softmax}(z)_k$, and this derivative is $0$ if and
only if $\log Z(z) = 0$.

Source: in substance, the z-loss of A. Chowdhery et al., *PaLM: Scaling language modeling with
pathways*, Journal of Machine Learning Research 24 (2023), and the penalty on the squared
log-normalizer of J. Devlin, R. Zbib, Z. Huang, T. Lamar, R. Schwartz and J. Makhoul, *Fast and
robust neural network joint models for statistical machine translation*, ACL 2014. Derived here: the
gradient and its zero. -/
theorem hasFDerivAt_zLoss (z : ι → ℝ) {α : ℝ} (hα : 0 < α) :
    HasFDerivAt (fun w => α * logSumExp w ^ 2) ((2 * α * logSumExp z) • dotL (softmax z)) z ∧
      ((2 * α * logSumExp z) • dotL (softmax z) = 0 ↔ logSumExp z = 0) := by
  refine ⟨?_, ⟨fun h => ?_, fun h => by rw [h, mul_zero, zero_smul]⟩⟩
  · have h := ((hasFDerivAt_logSumExp z).pow 2).const_mul α
    convert h using 1
    rw [smul_smul]
    congr 1
    ring
  · -- evaluate at the vector of ones: the softmax sums to one
    have h1 := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L fun _ => 1) h
    simp only [smul_apply, dotL_apply, zero_apply, smul_eq_mul] at h1
    have hs : (fun _ : ι => (1 : ℝ)) ⬝ᵥ softmax z = 1 := by
      simp [dotProduct, sum_softmax]
    rw [hs, mul_one] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)

end Cslib.MachineLearning.ZLoss
