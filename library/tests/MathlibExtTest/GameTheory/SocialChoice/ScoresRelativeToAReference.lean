/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ScoresRelativeToAReference
public import MathlibExt.Probability.FiniteProbability

@[expose] public section

/-!
# Tests for scores relative to a reference

* The arithmetic mean of the ratios is the sample mean of the ratios.
* Scores $(1, 4)$ and $(2, 2)$: the arithmetic means of the ratios are $1$ and $5/4$ relative to the
  first system and $5/4$ and $1$ relative to the second, a case of the equal-product statement.
* Each of these systems has the larger score on one task, so for each of them there is a reference
  that puts it strictly ahead.
* No reference puts a system strictly ahead of itself.
* Relative to either system the two geometric means of the ratios are equal.
* With one task, a relation with the four properties is the usual order of the positive scores.
* With no task, no relation agrees with the order of constant vectors.
* For two tasks the product order has the four properties, so the characterization is not vacuous,
  and $(1, 4)$ and its permutation $(4, 1)$ are related both ways.
* Weights $3/4$ and $1/4$ keep the comparison when one task of both vectors is multiplied by the
  same positive number and agree with the order of positive constant vectors, but put $(1, 4)$
  strictly below $(2, 2)$, since $\sqrt{2} < 2$, although the products are equal.
-/

open Finset
open MathlibExt.GameTheory.SocialChoice.ScoresRelativeToAReference

namespace MathlibExtTest.GameTheory.SocialChoice.ScoresRelativeToAReference

/-- The arithmetic mean of the ratios to a reference is the sample mean of the ratios. -/
example {n : ℕ} (r x : Fin n → ℝ) :
    meanRatio r x = MathlibExt.Probability.FiniteProbability.sampleMean fun i => x i / r i := by
  rw [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin]
  rfl

/-- The two systems of the example: scores $(1, 4)$ and $(2, 2)$. -/
abbrev sysA : Fin 2 → ℝ := ![1, 4]

/-- The second system of the example. -/
abbrev sysB : Fin 2 → ℝ := ![2, 2]

/-- Relative to the first system the means of the ratios are $1$ and $5/4$, relative to the
second system they are $5/4$ and $1$. -/
example : meanRatio sysA sysA = 1 ∧ meanRatio sysA sysB = 5 / 4 ∧
    meanRatio sysB sysA = 5 / 4 ∧ meanRatio sysB sysB = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [meanRatio, Fin.sum_univ_two]

/-- The example is a case of the equal-product statement: each system is behind the other when it
is the reference. -/
example : 1 < meanRatio sysA sysB ∧ 1 < meanRatio sysB sysA := by
  have h := (arithmetic_mean_depends_on_reference sysA sysB).2
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.prod_univ_two])
    (fun h => by have := congrFun h 0; norm_num at this)
  exact ⟨h.2.1, h.2.2.2⟩

/-- Each system wins one task, so for each system there is a reference that puts it strictly
ahead. -/
example : (∃ r : Fin 2 → ℝ, (∀ i, 0 < r i) ∧ meanRatio r sysB < meanRatio r sysA) ∧
    (∃ r : Fin 2 → ℝ, (∀ i, 0 < r i) ∧ meanRatio r sysA < meanRatio r sysB) :=
  ⟨(arithmetic_mean_depends_on_reference sysA sysB).1.2 ⟨1, by norm_num⟩,
    (arithmetic_mean_depends_on_reference sysB sysA).1.2 ⟨0, by norm_num⟩⟩

/-- No reference puts a system strictly ahead of itself. -/
example (x : Fin 3 → ℝ) :
    ¬ ∃ r : Fin 3 → ℝ, (∀ i, 0 < r i) ∧ meanRatio r x < meanRatio r x := fun h =>
  (((arithmetic_mean_depends_on_reference x x).1.1 h).elim fun _ hi => lt_irrefl _ hi)

/-- Relative to either system the two geometric means of the ratios are equal. -/
example : geomMean (fun i => sysA i / sysA i) = geomMean (fun i => sysB i / sysA i) ∧
    geomMean (fun i => sysA i / sysB i) = geomMean (fun i => sysB i / sysB i) := by
  have hA : ∀ i, 0 < sysA i := fun i => by fin_cases i <;> norm_num
  have hB : ∀ i, 0 < sysB i := fun i => by fin_cases i <;> norm_num
  have hp : ∏ i, sysA i = ∏ i, sysB i := by norm_num [Fin.prod_univ_two]
  exact ⟨((geometric_mean_ignores_reference (fun i => (hA i).le) (fun i => (hB i).le)
      hA).2.2).2 hp, ((geometric_mean_ignores_reference (fun i => (hA i).le)
      (fun i => (hB i).le) hB).2.2).2 hp⟩

/-- With one task, a relation with the four properties is the usual order of the positive scores. -/
example (R : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Prop)
    (htrans : ∀ x y z, (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, 0 < z i) →
      R x y → R y z → R x z)
    (hperm : ∀ x, (∀ i, 0 < x i) → ∀ σ : Equiv.Perm (Fin 1), R x (x ∘ σ))
    (hscale : ∀ x y, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ i t, 0 < t → R x y →
      R (Function.update x i (t * x i)) (Function.update y i (t * y i)))
    (hconst : ∀ c d : ℝ, 0 < c → 0 < d → (R (fun _ => c) (fun _ => d) ↔ d ≤ c))
    (x y : Fin 1 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    R x y ↔ y 0 ≤ x 0 := by
  rw [symmetric_scale_free_comparison R htrans hperm hscale hconst x y hx hy]
  simp

/-- With no task, no relation agrees with the order of constant vectors with positive values. -/
example (R : (Fin 0 → ℝ) → (Fin 0 → ℝ) → Prop) :
    ¬ ∀ c d : ℝ, 0 < c → 0 < d → (R (fun _ => c) (fun _ => d) ↔ d ≤ c) := by
  intro hconst
  have h1 := (hconst 1 1 one_pos one_pos).2 le_rfl
  have h2 := (hconst 1 2 one_pos two_pos).1
  have e : (fun _ : Fin 0 => (2 : ℝ)) = fun _ => 1 := funext fun i => i.elim0
  rw [e] at h2
  have := h2 h1
  norm_num at this

/-- For two tasks the product order satisfies the four properties, so the characterization is not
vacuous; a vector and its permutation are indifferent. -/
example : let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop :=
      fun x y => ∏ i, y i ^ (1 : ℝ) ≤ ∏ i, x i ^ (1 : ℝ)
    (∀ x y z, (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, 0 < z i) → R x y → R y z → R x z) ∧
    (∀ x, (∀ i, 0 < x i) → ∀ σ : Equiv.Perm (Fin 2), R x (x ∘ σ)) ∧
    (∀ x y, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ i t, 0 < t → R x y →
      R (Function.update x i (t * x i)) (Function.update y i (t * y i))) ∧
    (∀ c d : ℝ, 0 < c → 0 < d → (R (fun _ => c) (fun _ => d) ↔ d ≤ c)) ∧
    R sysA (sysA ∘ Equiv.swap 0 1) ∧ R (sysA ∘ Equiv.swap 0 1) sysA := by
  intro R
  obtain ⟨h1, h2, h3⟩ := weighted_product_comparison (fun _ : Fin 2 => (1 : ℝ))
  have hperm : ∀ x, (∀ i, 0 < x i) → ∀ σ : Equiv.Perm (Fin 2), R x (x ∘ σ) :=
    fun x _ σ => (h3 (fun _ _ => rfl) x σ).le
  refine ⟨fun x y z _ _ _ hxy hyz => hyz.trans hxy, hperm,
    fun x y hx hy i t ht hxy => (h1 x y (fun k => (hx k).le) (fun k => (hy k).le) i t ht).2 hxy,
    h2.2 (by norm_num), hperm _ (fun i => by fin_cases i <;> norm_num) _,
    (h3 (fun _ _ => rfl) sysA _).ge⟩

/-- Weights $3/4$ and $1/4$ keep the comparison when one task of both vectors is multiplied by the
same positive number and agree with the order of positive constant vectors, but order the two
systems of the example strictly, although their products are equal. -/
example : (∀ x y : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → ∀ i t, 0 < t →
      (∏ k, Function.update y i (t * y i) k ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) k ≤
          ∏ k, Function.update x i (t * x i) k ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) k ↔
        ∏ k, y k ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) k ≤ ∏ k, x k ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) k)) ∧
    ∏ i, sysA i = ∏ i, sysB i ∧
    ∏ i, sysA i ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) i < ∏ i, sysB i ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) i ∧
    (∀ c d : ℝ, 0 < c → 0 < d → (∏ i, d ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) i ≤
      ∏ i, c ^ (![3 / 4, 1 / 4] : Fin 2 → ℝ) i ↔ d ≤ c)) := by
  refine ⟨(weighted_product_comparison _).1, by norm_num [Fin.prod_univ_two], ?_,
    (weighted_product_comparison _).2.1.2 (by norm_num [Fin.sum_univ_two])⟩
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) = 2 ^ (1 / 2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) * 2 ^ (1 / 4 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [Real.one_rpow, one_mul, h4, h2]
  calc (2 : ℝ) ^ (1 / 2 : ℝ) < 2 ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

end MathlibExtTest.GameTheory.SocialChoice.ScoresRelativeToAReference
