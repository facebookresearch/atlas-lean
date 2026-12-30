/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import MathlibExt.InformationTheory.HammingJohnsonRates
import MathlibExt.InformationTheory.InformationMeasures

/-!
# Binary Fano inequality

For a uniform bit `X` and a bit `Y` that agrees with it with probability `p`, the mutual
information of `X` and `Y` is at least `1 - h(p)`, where `h` is the binary entropy in bits. The
joint law may have zero masses.

The proof follows the source: the pair `(X, Y)` and the pair formed by the agreement bit and `Y`
have the same entropy, and entropy is subadditive.

Reference: [J. Watrous, *The Theory of Quantum Information*][watrous2018theory], §5.3, Lemma 5.54,
pp. 304–305.
-/

@[expose] public section

namespace InformationTheory

/-- **Binary Fano inequality.** Let $q$ be a joint probability mass function for two bits
$X,Y$, with $X$ uniform. For the agreement probability $p = q(0,0) + q(1,1) \in [0,1]$,
$I(X;Y) \ge 1 - h_2(p)$, where mutual information and
binary entropy $h_2(p) = H(p,1-p)$ are in bits. Zero masses are allowed, with
$0 \log_2 0 = 0$, including when $p = 0$ or $p = 1$.

Source: [J. Watrous, *The Theory of Quantum Information* (§5.3, Lemma 5.54,
(5.300)–(5.305), pp. 304–305)][watrous2018theory]. -/
theorem binary_fano_inequality (q : PMF (Fin 2 × Fin 2))
    (hX : ∀ a, ((q.map Prod.fst) a).toReal = 1 / 2) (p : Set.Icc (0 : ℝ) 1)
    (hp : (q (0, 0)).toReal + (q (1, 1)).toReal = p) :
    1 - binaryEntropyBits p ≤ finiteMutualInformation q := by
  have hf : Function.Injective fun t : Fin 2 × Fin 2 ↦ (decide (t.1 = t.2), t.2) := by decide
  have h := shannonEntropy_le_add (q.map fun t : Fin 2 × Fin 2 ↦ (decide (t.1 = t.2), t.2))
  rw [shannonEntropy_map_of_injective q _ hf, PMF.map_comp, PMF.map_comp] at h
  change shannonEntropy q ≤ shannonEntropy (q.map fun t : Fin 2 × Fin 2 ↦ decide (t.1 = t.2)) +
    shannonEntropy (q.map Prod.snd) at h
  have he : ((q.map fun t : Fin 2 × Fin 2 ↦ decide (t.1 = t.2)) true).toReal = p := by
    rw [← hp, ← ENNReal.toReal_add (q.apply_ne_top _) (q.apply_ne_top _)]
    congr 1
    simp [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : shannonEntropy (q.map Prod.fst) = 1 := by
    have h₂ := shannonEntropy_mul_log_two (q.map Prod.fst)
    simp only [hX, Fin.sum_univ_two, one_div, Real.log_inv] at h₂
    exact mul_right_cancel₀ hl.ne' (by linarith)
  rw [shannonEntropy_eq_binEntropy_div_log_two
    (q.map fun t : Fin 2 × Fin 2 ↦ decide (t.1 = t.2)), he] at h
  rw [finiteMutualInformation_eq, hu, binaryEntropyBits]
  linarith

end InformationTheory
