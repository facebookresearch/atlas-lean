/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# A product of unary continuation probabilities

For a positive integer $k$, the infinite product of the probabilities
$e^{k(t+1)} / (1 + e^{k(t+1)})$ over $t \ge 0$ equals $2 / (-1; e^{-k})_\infty$, where
$(-1; q)_\infty$ is the infinite $q$-Pochhammer symbol `MetaMathlibExt.QPochhammer.qPochhammerInf`
(`Cslib.MachineLearning.LanguageModels.hasProd_exp_div_one_add_exp`).

## References

* [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent Neural
  Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, Appendix, Lemma 14,
  pp. 2270–2271)][chen2018recurrent] (not read; unverified).
-/

public section

namespace Cslib.MachineLearning.LanguageModels

open MetaMathlibExt.QPochhammer

/-- **A product of unary continuation probabilities.** For each positive integer $k$,

$$
\prod_{t=0}^{\infty} \frac{e^{k(t+1)}}{1 + e^{k(t+1)}} = \frac{2}{(-1; e^{-k})_\infty},
$$

where $(-1; q)_\infty$ is the infinite $q$-Pochhammer symbol `qPochhammerInf` with first argument
$-1$. The product converges unconditionally, as a product of complex numbers, to the right-hand
side; the argument $e^{-k}$ lies in the open unit disk because $k > 0$.

Source: [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent
Neural Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, Appendix, Lemma 14,
pp. 2270–2271)][chen2018recurrent] (not read; unverified). -/
theorem hasProd_exp_div_one_add_exp {k : ℕ} (hk : 0 < k) :
    HasProd
      (fun t : ℕ => ((Real.exp (k * (t + 1)) / (1 + Real.exp (k * (t + 1))) : ℝ) : ℂ))
      (2 / qPochhammerInf (-1) (Real.exp (-k) : ℂ) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.2 (neg_neg_of_pos (Nat.cast_pos.2 hk)))) := by
  set r : ℝ := Real.exp (-k) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (Nat.cast_pos.2 hk))
  -- each factor is `(1 + r ^ (t + 1))⁻¹`
  have hfac (t : ℕ) :
      Real.exp (k * (t + 1)) / (1 + Real.exp (k * (t + 1))) = (1 + r ^ (t + 1))⁻¹ := by
    have he : r ^ (t + 1) = (Real.exp (k * (t + 1)))⁻¹ := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have hpos : 0 < Real.exp (k * (t + 1)) := Real.exp_pos _
    rw [he]
    field_simp
    ring
  -- the shifted product `∏ (1 + r ^ (n + 1))` converges to a real number `G ≥ 1`
  have hs : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr0.le hr1)
  obtain ⟨G, hG⟩ := Real.multipliable_one_add_of_summable hs
  have hG1 : 1 ≤ G := ge_of_tendsto' hG fun s =>
    Finset.one_le_prod₀ fun n _ => le_add_of_nonneg_right (pow_nonneg hr0.le _)
  have hG0 : G ≠ 0 := (zero_lt_one.trans_le hG1).ne'
  -- adding the factor `1 + r ^ 0 = 2` gives the q-Pochhammer product
  have hGc : HasProd (fun n : ℕ => ((1 + r ^ (n + 1) : ℝ) : ℂ)) (G : ℂ) :=
    hG.map Complex.ofRealHom Complex.continuous_ofReal
  have hP : qPochhammerInf (-1) (r : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1) = 2 * (G : ℂ) := by
    have h2 := hGc.zero_mul (f := fun n : ℕ => ((1 + r ^ n : ℝ) : ℂ))
    have h1 := hasProd_qPochhammerInf (-1) (r : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1)
    refine h1.unique ?_
    convert h2 using 1
    · funext n
      push_cast
      ring
    · norm_num
  have hinv : HasProd (fun n : ℕ => (((1 + r ^ (n + 1))⁻¹ : ℝ) : ℂ)) ((G⁻¹ : ℝ) : ℂ) :=
    (hG.inv₀ hG0).map Complex.ofRealHom Complex.continuous_ofReal
  convert hinv using 1
  · funext t
    rw [hfac]
  · rw [hP]
    push_cast
    field_simp

end Cslib.MachineLearning.LanguageModels
