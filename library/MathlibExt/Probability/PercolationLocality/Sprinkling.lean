/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BernoulliPowerMix
public import MathlibExt.Probability.CorrelationInequalities.InfiniteBK

/-! # Power-law sprinkling for increasing Bernoulli events -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory Filter Topology
open scoped NNReal

private def weight {E : Type*} (p : ℝ) (_ : E) (b : Bool) := if b then p else 1 - p

private theorem weight_nn {E : Type*} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i : E) (b : Bool) :
    0 ≤ weight p i b := by cases b <;> simp [weight, hp₀, sub_nonneg.mpr hp₁]

private theorem fin_sprinkle {p θ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hθ : 1 ≤ θ)
    (n : ℕ) (A : Set (ConfigSpace (Fin n))) (hA : IsIncreasing A) :
    wprob (weight (p ^ θ)) A ≤ (wprob (weight p) A) ^ θ := by
  classical
  induction n with
  | zero =>
    have hw (q : ℝ) : wprob (weight q) A = A.indicator (fun _ => (1 : ℝ)) (fun _ => false) := by
      rw [wprob, Finset.univ_unique, Finset.sum_singleton]
      simp only [pweight, Fin.prod_univ_zero, mul_one]
      exact congrArg (A.indicator (fun _ => (1 : ℝ))) (Subsingleton.elim _ _)
    rw [hw, hw]
    by_cases ha : (fun _ => false) ∈ A <;> simp [ha, Real.zero_rpow (by linarith : θ ≠ 0)]
  | succ n ih =>
    let a := wprob (weight p) (slice A true)
    let b := wprob (weight p) (slice A false)
    have hb : 0 ≤ b := Finset.sum_nonneg fun ω _ => mul_nonneg
      (Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (pweight_nonneg (weight_nn hp₀ hp₁) ω)
    have hba : b ≤ a := wprob_mono (weight_nn hp₀ hp₁) (slice_false_subset_true hA)
    rw [wprob_slice, wprob_slice (weight p)]
    change (1 - p ^ θ) * wprob (weight (p ^ θ)) (slice A false) +
        p ^ θ * wprob (weight (p ^ θ)) (slice A true) ≤ ((1 - p) * b + p * a) ^ θ
    apply le_trans _ (bernoulli_mix_pow_le hp₀ hp₁ hθ hb hba)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ (slice_isIncreasing hA false))
      (sub_nonneg.mpr (Real.rpow_le_one hp₀ hp₁ (by linarith))))
      (mul_le_mul_of_nonneg_left (ih _ (slice_isIncreasing hA true)) (Real.rpow_nonneg hp₀ _))

/-- **Sprinkling for finite increasing events.** For $0\le p\le1$ and real $\theta\ge1$,
the probability of any increasing event on finitely many independent bonds at density
$p^\theta$ is at most its probability at density $p$ raised to $\theta$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem finite_sprinkling {E : Type*} [Fintype E] [DecidableEq E] (A : Set (ConfigSpace E))
    (hA : IsIncreasing A) {p θ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hθ : 1 ≤ θ) :
    prob (p ^ θ) A ≤ prob p A ^ θ := by
  classical
  let e := Fintype.equivFin E
  change wprob (weight (p ^ θ)) A ≤ (wprob (weight p) A) ^ θ
  rw [wprob_transfer e _ A, wprob_transfer e (weight p) A]
  exact fin_sprinkle hp₀ hp₁ hθ _ _ (hA.preimage (fun _ _ => cfgEquiv_mono e))

/-- **Sprinkling for cylinder events.** The real-power comparison holds for every increasing
event determined by a finite window $F$ in a countable Bernoulli product.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem cylinder_sprinkling {E : Type*} [Countable E] {A : Set (ConfigSpace E)} {F : Finset E}
    (hA : IsIncreasing A) (hF : StatMech.DependsOn A (F : Set E))
    (p : ℝ≥0) (hp : p ≤ 1) {θ : ℝ} (hθ : 1 ≤ θ) :
    (bernoulliProductMeasure (E := E) (p ^ θ) (NNReal.rpow_le_one hp (by linarith))).real A ≤
      (bernoulliProductMeasure (E := E) p hp).real A ^ θ := by
  classical
  rw [realProb_cylinder_eq_prob _ _ _ F (ih_indicator_dependsOn_of_event hF),
    realProb_cylinder_eq_prob _ _ _ F (ih_indicator_dependsOn_of_event hF)]
  exact finite_sprinkling _ (isIncreasing_restrict_image _ hA F) p.2 hp hθ

end MathlibExt.Probability.PercolationLocality
