/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret
public import Mathlib.Data.Finset.Card

/-!
# A fixed best-response selector has zero swap regret under perfect binary calibration

This module proves `swapRegret_bestResponse_le_two_mul_calibrationError`: an agent with a finite
nonempty action set and `[0, 1]` utilities who uses one fixed best-response selector for each
binary forecast value has total swap regret at most twice the unnormalized ℓ₁ calibration error of
the forecasts. The proof groups rounds by forecast value, splits each group by outcome, and bounds
the gain of any action remapping on each group using best-response optimality and the `[0, 1]`
utility bounds.

## References

* R. Kleinberg, R. Paes Leme, J. Schneider, and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent*, COLT (2023), arXiv:2307.00168, Theorem 12.
* D. P. Foster and R. V. Vohra, *Calibrated Learning and Correlated Equilibrium*,
Games and Economic Behavior 21 (1997).
-/

open scoped BigOperators

namespace MathlibExt.GameTheory.Regret

/-- Playing the `Pi.single` weight at `c` incurs the loss of `c`. -/
private theorem sum_pi_single_mul {A : Type*} [Fintype A] [DecidableEq A]
    (g : A → ℝ) (c : A) : ∑ a, Pi.single (M := fun _ => ℝ) c (1 : ℝ) a * g a = g c := by
  have h₀ : ∀ b ∈ (Finset.univ : Finset A),
      b ≠ c → Pi.single (M := fun _ => ℝ) c (1 : ℝ) b * g b = 0 := by
    intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  have h₁ : c ∉ Finset.univ → Pi.single (M := fun _ => ℝ) c (1 : ℝ) c * g c = 0 := by
    intro h
    exact absurd (Finset.mem_univ c) h
  simpa using Finset.sum_eq_single (s := Finset.univ)
    (f := fun a => Pi.single (M := fun _ => ℝ) c (1 : ℝ) a * g a) c h₀ h₁

open scoped Classical in
/-- On rounds sharing forecast `v`, any remapped action gains at most twice the calibration error
at `v`: the gain splits into a best-response gap, which is nonpositive, and a miscalibration term
bounded by the utility range. -/
private theorem fiber_gain_le_two_mul_abs_calibrationError {A : Type*} {T : ℕ}
    (y : Fin T → Bool) (p : Fin T → ℝ)
    (u : A → Bool → ℝ) (best : ℝ → A)
    (hu : ∀ a b, u a b ∈ Set.Icc 0 1)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false)
    (δ : A → A) (v : ℝ) (hv : v ∈ Finset.univ.image p) :
    (∑ t ∈ Finset.univ.filter (fun t => p t = v),
        (u (δ (best (p t))) (y t) - u (best (p t)) (y t)))
      ≤ 2 * |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
        v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
  have hred : (∑ t ∈ Finset.univ.filter (fun t => p t = v),
        (u (δ (best (p t))) (y t) - u (best (p t)) (y t)))
      = ∑ t ∈ Finset.univ.filter (fun t => p t = v),
        (u (δ (best v)) (y t) - u (best v) (y t)) := by
    apply Finset.sum_congr rfl
    intro t ht
    have hpv : p t = v := (Finset.mem_filter.mp ht).2
    rw [hpv]
  have hsplit : (∑ t ∈ Finset.univ.filter (fun t => p t = v),
        (u (δ (best v)) (y t) - u (best v) (y t)))
      = (∑ t ∈ (Finset.univ.filter (fun t => p t = v)).filter (fun t => y t = true),
          (u (δ (best v)) (y t) - u (best v) (y t)))
        + ∑ t ∈ (Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true),
          (u (δ (best v)) (y t) - u (best v) (y t)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hM : (Finset.univ.filter (fun t => p t = v)).filter (fun t => y t = true)
      = Finset.univ.filter (fun t => p t = v ∧ y t = true) :=
    Finset.filter_filter _ _ _
  have hMconst : ∀ t ∈ Finset.univ.filter (fun t => p t = v ∧ y t = true),
      (u (δ (best v)) (y t) - u (best v) (y t))
        = (u (δ (best v)) true - u (best v) true) := by
    intro t ht
    have hy : y t = true := (Finset.mem_filter.mp ht).2.2
    rw [hy]
  have hMc : (∑ t ∈ Finset.univ.filter (fun t => p t = v ∧ y t = true),
        (u (δ (best v)) (y t) - u (best v) (y t)))
      = ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
        * (u (δ (best v)) true - u (best v) true) := by
    calc (∑ t ∈ Finset.univ.filter (fun t => p t = v ∧ y t = true),
            (u (δ (best v)) (y t) - u (best v) (y t)))
        = ∑ t ∈ Finset.univ.filter (fun t => p t = v ∧ y t = true),
            (u (δ (best v)) true - u (best v) true) :=
          Finset.sum_congr rfl hMconst
      _ = ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
          * (u (δ (best v)) true - u (best v) true) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hNconst : ∀ t ∈ (Finset.univ.filter (fun t => p t = v)).filter
      (fun t => ¬ y t = true),
      (u (δ (best v)) (y t) - u (best v) (y t))
        = (u (δ (best v)) false - u (best v) false) := by
    intro t ht
    have hnot : ¬ y t = true := (Finset.mem_filter.mp ht).2
    have hy : y t = false := by
      cases hy' : y t
      · rfl
      · exact absurd hy' hnot
    rw [hy]
  have hNc : (∑ t ∈ (Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true),
        (u (δ (best v)) (y t) - u (best v) (y t)))
      = (((Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true)).card : ℝ)
        * (u (δ (best v)) false - u (best v) false) := by
    calc (∑ t ∈ (Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true),
            (u (δ (best v)) (y t) - u (best v) (y t)))
        = ∑ t ∈ (Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true),
            (u (δ (best v)) false - u (best v) false) :=
          Finset.sum_congr rfl hNconst
      _ = (((Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true)).card : ℝ)
          * (u (δ (best v)) false - u (best v) false) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit_card : (Finset.univ.filter (fun t => p t = v ∧ y t = true)).card
      + ((Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true)).card
      = (Finset.univ.filter (fun t => p t = v)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun t => p t = v)) (fun t => y t = true)
    calc (Finset.univ.filter (fun t => p t = v ∧ y t = true)).card
          + ((Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true)).card
        = ((Finset.univ.filter (fun t => p t = v)).filter (fun t => y t = true)).card
          + ((Finset.univ.filter (fun t => p t = v)).filter (fun t => ¬ y t = true)).card := by
          rw [hM]
      _ = (Finset.univ.filter (fun t => p t = v)).card := h
  have hNcard : (((Finset.univ.filter (fun t => p t = v)).filter
        (fun t => ¬ y t = true)).card : ℝ)
      = ((Finset.univ.filter fun t => p t = v).card : ℝ)
        - ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) := by
    have h2 : ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
          + (((Finset.univ.filter (fun t => p t = v)).filter
            (fun t => ¬ y t = true)).card : ℝ)
        = ((Finset.univ.filter fun t => p t = v).card : ℝ) := by
      exact_mod_cast hsplit_card
    linarith
  have hS : (∑ t ∈ Finset.univ.filter (fun t => p t = v),
        (u (δ (best v)) (y t) - u (best v) (y t)))
      = ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
          * (u (δ (best v)) true - u (best v) true)
        + (((Finset.univ.filter fun t => p t = v).card : ℝ)
          - ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ))
          * (u (δ (best v)) false - u (best v) false) := by
    rw [hsplit, hM, hMc, hNc, hNcard]
  have halg : ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
        * (u (δ (best v)) true - u (best v) true)
      + (((Finset.univ.filter fun t => p t = v).card : ℝ)
        - ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ))
        * (u (δ (best v)) false - u (best v) false)
      = (((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
        - v * ((Finset.univ.filter fun t => p t = v).card : ℝ))
        * ((u (δ (best v)) true - u (best v) true)
          - (u (δ (best v)) false - u (best v) false))
        + ((Finset.univ.filter fun t => p t = v).card : ℝ)
          * (v * (u (δ (best v)) true - u (best v) true)
            + (1 - v) * (u (δ (best v)) false - u (best v) false)) := by
    ring
  have hE : v * (u (δ (best v)) true - u (best v) true)
      + (1 - v) * (u (δ (best v)) false - u (best v) false) ≤ 0 := by
    have h := hbest v hv (δ (best v))
    have hring : v * (u (δ (best v)) true - u (best v) true)
        + (1 - v) * (u (δ (best v)) false - u (best v) false)
        = (v * u (δ (best v)) true + (1 - v) * u (δ (best v)) false)
          - (v * u (best v) true + (1 - v) * u (best v) false) := by
      ring
    rw [hring]
    linarith
  have hD : |(u (δ (best v)) true - u (best v) true)
      - (u (δ (best v)) false - u (best v) false)| ≤ 2 := by
    obtain ⟨hb1lo, hb1hi⟩ := Set.mem_Icc.mp (hu (δ (best v)) true)
    obtain ⟨hb0lo, hb0hi⟩ := Set.mem_Icc.mp (hu (δ (best v)) false)
    obtain ⟨ha1lo, ha1hi⟩ := Set.mem_Icc.mp (hu (best v) true)
    obtain ⟨ha0lo, ha0hi⟩ := Set.mem_Icc.mp (hu (best v) false)
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hnE : ((Finset.univ.filter fun t => p t = v).card : ℝ)
      * (v * (u (δ (best v)) true - u (best v) true)
        + (1 - v) * (u (δ (best v)) false - u (best v) false)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE
  have hfinal : ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
        * (u (δ (best v)) true - u (best v) true)
      + (((Finset.univ.filter fun t => p t = v).card : ℝ)
        - ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ))
        * (u (δ (best v)) false - u (best v) false)
      ≤ 2 * |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
        v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
    calc ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
            * (u (δ (best v)) true - u (best v) true)
          + (((Finset.univ.filter fun t => p t = v).card : ℝ)
            - ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ))
            * (u (δ (best v)) false - u (best v) false)
        = (((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
          - v * ((Finset.univ.filter fun t => p t = v).card : ℝ))
          * ((u (δ (best v)) true - u (best v) true)
            - (u (δ (best v)) false - u (best v) false))
          + ((Finset.univ.filter fun t => p t = v).card : ℝ)
            * (v * (u (δ (best v)) true - u (best v) true)
              + (1 - v) * (u (δ (best v)) false - u (best v) false)) := halg
      _ ≤ (((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
          - v * ((Finset.univ.filter fun t => p t = v).card : ℝ))
          * ((u (δ (best v)) true - u (best v) true)
            - (u (δ (best v)) false - u (best v) false)) + 0 :=
          add_le_add_right hnE _
      _ = (((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
          - v * ((Finset.univ.filter fun t => p t = v).card : ℝ))
          * ((u (δ (best v)) true - u (best v) true)
            - (u (δ (best v)) false - u (best v) false)) :=
          add_zero _
      _ ≤ |(((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
          - v * ((Finset.univ.filter fun t => p t = v).card : ℝ))
          * ((u (δ (best v)) true - u (best v) true)
            - (u (δ (best v)) false - u (best v) false))| :=
          le_abs_self _
      _ = |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)|
          * |(u (δ (best v)) true - u (best v) true)
            - (u (δ (best v)) false - u (best v) false)| :=
          abs_mul _ _
      _ ≤ |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| * 2 :=
          mul_le_mul_of_nonneg_left hD (abs_nonneg _)
      _ = 2 * |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| :=
          mul_comm _ _
  calc (∑ t ∈ Finset.univ.filter (fun t => p t = v),
          (u (δ (best (p t))) (y t) - u (best (p t)) (y t)))
      = ∑ t ∈ Finset.univ.filter (fun t => p t = v),
        (u (δ (best v)) (y t) - u (best v) (y t)) := hred
    _ = ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ)
        * (u (δ (best v)) true - u (best v) true)
        + (((Finset.univ.filter fun t => p t = v).card : ℝ)
          - ((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ))
          * (u (δ (best v)) false - u (best v) false) := hS
    _ ≤ 2 * |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
        v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := hfinal

open scoped Classical in
/-- For utilities in `[0, 1]`, best responding to binary forecasts with a fixed selector on a finite
nonempty action set has total swap regret at most twice the unnormalized ℓ₁ calibration error. The
sum runs over distinct observed forecast values; its two counts are the number of positive outcomes
and the number of rounds at that value. Deterministic play is represented by `Pi.single`, and
utilities are converted to losses by `1 - u`. The hypothesis `hp` that the forecasts lie in `[0, 1]`
is the source's; the proof does not use it.

Source: R. Kleinberg, R. Paes Leme, J. Schneider, and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent*, COLT (2023), arXiv:2307.00168, Theorem 12. Rescaling its utilities from `[-1, 1]`
to `[0, 1]` halves regret and changes the constant from `4` to `2`. See also D. P. Foster and
R. V. Vohra, *Calibrated Learning and Correlated Equilibrium*, Games and Economic Behavior 21
(1997). -/
public theorem swapRegret_bestResponse_le_two_mul_calibrationError
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (y : Fin T → Bool) (p : Fin T → ℝ) (u : A → Bool → ℝ) (best : ℝ → A)
    (hp : ∀ t, p t ∈ Set.Icc 0 1) (hu : ∀ a b, u a b ∈ Set.Icc 0 1)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) :
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
  have hEL : expectedLoss (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t))
      = ∑ t, (1 - u (best (p t)) (y t)) := by
    unfold expectedLoss
    apply Finset.sum_congr rfl
    intro t _
    exact sum_pi_single_mul _ _
  have hF : ∀ δ : A → A, (∑ t, ∑ a, Pi.single (M := fun _ => ℝ) (best (p t)) 1 a
        * (1 - u (δ a) (y t)))
      = ∑ t, (1 - u (δ (best (p t))) (y t)) := by
    intro δ
    apply Finset.sum_congr rfl
    intro t _
    exact sum_pi_single_mul _ _
  have key : ∀ δ : A → A, (∑ t, (1 - u (best (p t)) (y t)))
      - (∑ t, (1 - u (δ (best (p t))) (y t)))
      ≤ 2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
    have hsub : ∀ δ : A → A, (∑ t, (1 - u (best (p t)) (y t)))
        - (∑ t, (1 - u (δ (best (p t))) (y t)))
        = ∑ t, ((1 - u (best (p t)) (y t)) - (1 - u (δ (best (p t))) (y t))) := by
      intro δ
      exact (Finset.sum_sub_distrib _ _).symm
    have hfib : ∀ δ : A → A, (∑ t, ((1 - u (best (p t)) (y t))
          - (1 - u (δ (best (p t))) (y t))))
        = ∑ v ∈ Finset.univ.image p, ∑ t ∈ Finset.univ.filter (fun t => p t = v),
          ((1 - u (best (p t)) (y t)) - (1 - u (δ (best (p t))) (y t))) := by
      intro δ
      exact (Finset.sum_fiberwise_of_maps_to
        (fun t _ => Finset.mem_image_of_mem p (Finset.mem_univ t)) _).symm
    have hdiff : ∀ δ : A → A, (∑ t, (1 - u (best (p t)) (y t)))
        - (∑ t, (1 - u (δ (best (p t))) (y t)))
        = ∑ v ∈ Finset.univ.image p, ∑ t ∈ Finset.univ.filter (fun t => p t = v),
          (u (δ (best (p t))) (y t) - u (best (p t)) (y t)) := by
      intro δ
      calc (∑ t, (1 - u (best (p t)) (y t))) - (∑ t, (1 - u (δ (best (p t))) (y t)))
          = ∑ t, ((1 - u (best (p t)) (y t)) - (1 - u (δ (best (p t))) (y t))) :=
            hsub δ
        _ = ∑ v ∈ Finset.univ.image p, ∑ t ∈ Finset.univ.filter (fun t => p t = v),
            ((1 - u (best (p t)) (y t)) - (1 - u (δ (best (p t))) (y t))) :=
            hfib δ
        _ = ∑ v ∈ Finset.univ.image p, ∑ t ∈ Finset.univ.filter (fun t => p t = v),
            (u (δ (best (p t))) (y t) - u (best (p t)) (y t)) := by
            apply Finset.sum_congr rfl
            intro v _
            apply Finset.sum_congr rfl
            intro t _
            ring
    intro δ
    rw [hdiff δ, Finset.mul_sum]
    exact Finset.sum_le_sum
      (fun v hv => fiber_gain_le_two_mul_abs_calibrationError y p u best hu hbest δ v hv)
  unfold swapRegret
  simp only [hEL, hF]
  have hle : (∑ t, (1 - u (best (p t)) (y t)))
      - (2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)|)
      ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun δ : A → A => ∑ t, (1 - u (δ (best (p t))) (y t))) :=
    Finset.le_inf' _ _ (fun δ _ => by
      change (∑ t, (1 - u (best (p t)) (y t)))
        - (2 * ∑ v ∈ Finset.univ.image p,
          |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
            v * ((Finset.univ.filter fun t => p t = v).card : ℝ)|)
        ≤ ∑ t, (1 - u (δ (best (p t))) (y t))
      linarith [key δ])
  linarith

end MathlibExt.GameTheory.Regret
