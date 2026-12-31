/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# The PAC-Bayes bound for finite classes

For a finite nonempty class $H$ and a loss $\ell(h, z) \in [0, 1]$ measurable in $z$, write $L_D(h)$
for the risk under a probability law $D$ and $L_S(h)$ for the empirical risk on a sample $S$ of
$m \ge 2$ independent draws from $D$. For $\delta > 0$, outside an event of outer probability at
most $\delta$, every $h \in H$ satisfies (`pacBayes_finiteClass`)

$$
L_D(h) \le L_S(h) + \sqrt{\frac{\log \lvert H \rvert + \log(m/\delta)}{2(m - 1)}}.
$$

This is McAllester's PAC-Bayes bound for the uniform prior and the point masses as posteriors. For
a finite class the uniform deviation bound of `FiniteClass` gives more: Hoeffding's inequality and a
union bound have $\log 2$ in place of $\log m$ and $m$ in place of $m - 1$, so the bound above is
derived from it.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Section 31.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **PAC-Bayes bound for finite classes: for a finite nonempty class $H$, a probability law $D$
on $Z$, a loss $\ell$ with values in $[0, 1]$ whose sections $\ell(h, \cdot)$ are measurable, a
sample size $m \ge 2$ and $\delta > 0$, outside an event of outer probability at most $\delta$
under $m$ independent draws $S$ from $D$, every $h \in H$ satisfies
$L_D(h) \le L_S(h) + \sqrt{(\log |H| + \log(m/\delta))/(2(m - 1))}$.** Here
$L_D(h) = \int \ell(h, z)\, dD(z)$ is the risk and $L_S(h) = \frac1m \sum_j \ell(h, S_j)$ the
empirical risk. For $\delta > m \lvert H \rvert$ the square root is read as $0$, and the bound on
the probability is trivial.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Section 31.1; derived here from the
uniform deviation of a finite class, measureReal_exists_abs_empiricalRisk_sub_risk_ge_le. -/
theorem pacBayes_finiteClass {H Z : Type*} [Fintype H] [Nonempty H] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (ℓ : H → Z → ℝ) (hℓ : ∀ h, Measurable (ℓ h))
    (hℓ01 : ∀ h z, ℓ h z ∈ Icc 0 1) (m : ℕ) [NeZero m] (hm : 2 ≤ m) {δ : ℝ} (hδ₀ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ h, risk ℓ D h ≤ empiricalRisk ℓ S h +
      √((Real.log (Fintype.card H) + Real.log (m / δ)) / (2 * (m - 1)))} ≤
      ENNReal.ofReal δ := by
  set t := √((Real.log (Fintype.card H) + Real.log (m / δ)) / (2 * (m - 1))) with ht
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcard : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hdev := measureReal_exists_abs_empiricalRisk_sub_risk_ge_le
    (μ := Measure.pi fun _ : Fin m ↦ D) (Z := fun (j : Fin m) (S : Fin m → Z) ↦ S j)
    (iIndepFun_pi fun _ ↦ aemeasurable_id) (fun j ↦ measurable_pi_apply j)
    (fun j ↦ (measurePreserving_eval _ j).map_eq) hℓ (ℓ := 1)
    (fun h ↦ ae_of_all _ (hℓ01 h)) (sqrt_nonneg _ : 0 ≤ t)
  have hle : 2 * (Fintype.card H : ℝ) * exp (-2 * m * t ^ 2 / 1 ^ 2) ≤ δ := by
    have hlog : Real.log (Fintype.card H) + Real.log (m / δ) =
        Real.log (Fintype.card H * (m / δ)) := (log_mul (by positivity) (by positivity)).symm
    rcases lt_or_ge (Real.log (Fintype.card H * (m / δ))) 0 with hneg | hpos
    · have ht0 : t = 0 := by
        rw [ht, hlog]
        exact sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hneg.le (by linarith))
      have h1 : (Fintype.card H : ℝ) * (m / δ) < 1 := by
        by_contra h
        exact absurd (log_nonneg (not_lt.1 h)) (not_le.2 hneg)
      rw [mul_div_assoc', div_lt_one hδ₀] at h1
      rw [ht0]
      have : exp (-2 * m * (0 : ℝ) ^ 2 / 1 ^ 2) = 1 := by simp
      rw [this, mul_one]
      nlinarith
    · have ht2 : t ^ 2 = Real.log (Fintype.card H * (m / δ)) / (2 * (m - 1)) := by
        rw [ht, hlog, sq_sqrt (div_nonneg hpos (by linarith))]
      have hexp : -2 * m * t ^ 2 / 1 ^ 2 ≤ -Real.log (Fintype.card H * (m / δ)) := by
        rw [ht2]
        set L := Real.log (Fintype.card H * (m / δ))
        have hm1 : (0 : ℝ) < 2 * (m - 1) := by linarith
        have hL : L ≤ 2 * m * L / (2 * (m - 1)) := (le_div_iff₀ hm1).2 (by nlinarith)
        calc -2 * m * (L / (2 * (m - 1))) / 1 ^ 2 = -(2 * m * L / (2 * (m - 1))) := by ring
          _ ≤ -L := neg_le_neg hL
      calc 2 * (Fintype.card H : ℝ) * exp (-2 * m * t ^ 2 / 1 ^ 2)
          ≤ 2 * (Fintype.card H : ℝ) * exp (-Real.log (Fintype.card H * (m / δ))) := by gcongr
        _ = 2 * δ / m := by
            rw [exp_neg, exp_log (by positivity)]
            field_simp
        _ ≤ δ := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
  calc (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ h, risk ℓ D h ≤ empiricalRisk ℓ S h + t}
      ≤ (Measure.pi fun _ : Fin m ↦ D)
          {S | ∃ h, t ≤ |empiricalRisk ℓ (fun j ↦ S j) h - risk ℓ D h|} := by
        refine measure_mono fun S hS ↦ ?_
        simp only [mem_ofPred_eq, not_forall, not_le] at hS ⊢
        obtain ⟨h, hh⟩ := hS
        exact ⟨h, le_abs.2 (Or.inr (by linarith))⟩
    _ ≤ ENNReal.ofReal δ := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hdev.trans hle)

end CSLibExt.MachineLearning.GeneralizationBounds
