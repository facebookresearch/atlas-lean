/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.CyclicGeneSwitch
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

open Biology.CyclicGeneSwitch Set

-- Strict positivity of all the regulators supplies the endpoint condition.
example (n : ℕ) (F : ℕ → ℝ → ℝ) (h : ∀ i < n + 1, ∀ x ≥ 0, 0 < F i x) :
    0 < cascade F (n + 1) 0 := by
  induction n with
  | zero => exact h 0 zero_lt_one 0 le_rfl
  | succ k ih =>
    exact h _ (Nat.lt_succ_self _) _ (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).le

-- The identity followed by a shifted version of the concave-weight example.
private def response (c t : ℝ) := c + 6 * (1 - (1 + t) ^ (-(1 / 2) : ℝ))

private def loop (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | _ + 1 => response c

private lemma response_deriv (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (response c) (3 * (1 + t) ^ (-(3 / 2) : ℝ)) t := by
  have hp : 0 < 1 + t := by linarith
  have h := ((hasDerivAt_id' t).const_add 1).rpow_const (p := -(1 / 2)) (Or.inl hp.ne')
  refine (((h.const_sub 1).const_mul 6).const_add c).congr_deriv ?_
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
  ring

private lemma response_weight (c : ℝ) : StrictConcaveOn ℝ (Ici 0) (weight (response c)) := by
  have hw (t : ℝ) (ht : 0 ≤ t) : weight (response c) t = (1 + t) ^ (3 / 4 : ℝ) / √3 := by
    have hp : 0 < 1 + t := by linarith
    have hd := (response_deriv c ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [weight, hd, abs_of_pos (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_eq_rpow ((1 + t) ^ (-(3 / 2) : ℝ)), ← Real.rpow_mul hp.le,
      show -(3 / 2 : ℝ) * (1 / 2) = -(3 / 4) by norm_num, Real.rpow_neg hp.le]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := (Real.strictConcaveOn_rpow (p := 3 / 4) (by norm_num) (by norm_num)).2
    (show 1 + x ∈ Ici (0 : ℝ) from add_nonneg zero_le_one hx)
    (show 1 + y ∈ Ici (0 : ℝ) from add_nonneg zero_le_one hy) (fun e => hxy (add_left_cancel e))
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [hw x hx, hw y hy, hw _ (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)),
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  rw [show a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) by linarith] at h
  exact div_lt_div_of_pos_right h (by positivity)

-- At c = 0 both (0,0) and (3,3) are equilibria: the strict concavity alone does not suffice.
example : StrictConcaveOn ℝ (Ici 0) (weight (loop 0 1)) ∧ cascade (loop 0) 2 0 = 0 ∧
    field (loop 0) 1 (fun _ => 0) = 0 ∧ field (loop 0) 1 (fun _ => 3) = 0 := by
  have h : (1 + 3 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 + 3), ← Real.sqrt_eq_rpow,
      show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨response_weight _, by simp [cascade, loop, response], ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [field, loop, response]
  · have e : response 0 3 = 3 := by unfold response; rw [h]; norm_num
    funext i
    fin_cases i <;> simp [field, loop, e]

-- A positive shift gives a positive return at zero. The hypotheses on the regulators
-- also hold at zero shift, where the two displayed equilibria prevent uniqueness.
example (c : ℝ) (hc : 0 ≤ c) :
    cascade (loop c) 2 0 = c ∧ (0 < c → {q ∈ Ici 0 | field (loop c) 1 q = 0}.encard ≤ 1) := by
  have hs : ContDiffOn ℝ 3 (response c) (Ici 0) := by
    intro t ht
    have hp : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
    exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub
      ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hp.ne')))).contDiffWithinAt
  have hpos (z : ℝ) (hz : 0 ≤ z) : 0 < 3 * (1 + z) ^ (-(3 / 2) : ℝ) := by positivity
  have hm : MonotoneOn (response c) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hs.continuousOn
      (f' := fun z => 3 * (1 + z) ^ (-(3 / 2) : ℝ)) ?_ ?_
    · exact fun z hz => (response_deriv c (interior_subset hz)).hasDerivWithinAt
    · exact fun z hz => (hpos z (interior_subset hz)).le
  have h0 : response c 0 = c := by simp [response]
  have he : cascade (loop c) 2 0 = c := by simp [cascade, loop, h0]
  refine ⟨he, ?_⟩
  suffices 0 < cascade (loop c) 2 0 → {q ∈ Ici 0 | field (loop c) 1 q = 0}.encard ≤ 1 by
    rwa [he] at this
  have heven : Even {i : Fin 2 | StrictAntiOn (loop c i.val) (Ici 0)}.ncard := by
    have hn (i : Fin 2) : ¬ StrictAntiOn (loop c i.val) (Ici 0) := by
      intro ha
      have hle : MonotoneOn (loop c i.val) (Ici 0) := by
        cases i.val with
        | zero => exact monotoneOn_id
        | succ j => exact hm
      exact (ha (a := 0) (b := 1) le_rfl zero_le_one zero_lt_one).not_ge
        (hle le_rfl zero_le_one zero_le_one)
    simp [hn]
  refine fun h => ((gamma_half_convexity_criterion_for_cyclic_odes 0 (loop c)
    ?_ ?_ ?_ ?_ heven).2.2 ?_ ⟨1, by decide, response_weight c⟩ h).1
  · rintro (_ | i) _
    · exact contDiffOn_id
    · exact hs
  · rintro (_ | i) _ z hz
    · exact hz
    · exact (show 0 ≤ response c 0 by rw [h0]; exact hc).trans (hm le_rfl hz hz)
  · rintro (_ | i) _
    · exact .inl monotoneOn_id
    · exact .inl hm
  · rintro (_ | i) _ z hz
    · simp [loop, derivWithin_id _ _ (uniqueDiffOn_Ici _ _ hz)]
    · rw [loop, (response_deriv c hz).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hz)]
      exact abs_pos.mpr (hpos z hz).ne'
  · rintro (_ | i) _
    · refine (concaveOn_const (1 : ℝ) (convex_Ici _)).congr fun z hz => ?_
      simp [loop, weight, derivWithin_id _ _ (uniqueDiffOn_Ici _ _ hz)]
    · exact (response_weight c).concaveOn

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLyapunovStableOn)

-- For decreasing regulators exp(−x), the weight is exp(x/2).
example (n : ℕ) (hn : Even (n + 2))
    (hfix : ∀ x ∈ Ici (0 : ℝ), cascade (fun _ y => Real.exp (-y)) (n + 2) x = x →
      derivWithin (cascade (fun _ y => Real.exp (-y)) (n + 2)) (Ici 0) x ≠ 1) :
    let V := field (fun _ x => Real.exp (-x)) (n + 1)
    {q ∈ {q ∈ Ici 0 | V q = 0} | IsLyapunovStableOn V (Ici 0) q}.encard ≤ 2 := by
  let f := fun x : ℝ => Real.exp (-x)
  have hd (x : ℝ) (hx : 0 ≤ x) : derivWithin f (Ici 0) x = -Real.exp (-x) := by
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg
    simpa [f, Function.comp_def] using h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hx)
  have hw (x : ℝ) (hx : 0 ≤ x) : weight f x = Real.exp (x / 2) := by
    rw [weight, hd x hx, abs_neg, abs_of_pos (Real.exp_pos _), Real.sqrt_eq_rpow,
      ← Real.exp_mul, ← Real.exp_neg]
    ring_nf
  have hsc : StrictConvexOn ℝ (Ici 0) (weight f) := by
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have h := strictConvexOn_exp.2 (mem_univ (x / 2)) (mem_univ (y / 2))
      (by intro e; apply hxy; linarith) ha hb hab
    rw [hw x hx, hw y hy, hw _ (convex_Ici (𝕜 := ℝ) 0 hx hy ha.le hb.le hab)]
    simpa only [smul_eq_mul, add_div, mul_div_assoc] using h
  have ha : StrictAntiOn f (Ici 0) := fun _ _ _ _ h => Real.exp_lt_exp.mpr (neg_lt_neg h)
  have heven : Even { _i : Fin (n + 2) | StrictAntiOn f (Ici 0)}.ncard := by simpa [ha] using hn
  exact ((gamma_half_convexity_criterion_for_cyclic_odes n (fun _ => f)
    (fun _ _ => by unfold f; fun_prop) (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ _ => .inr ha.antitoneOn)
    (fun _ _ x hx => by rw [hd x hx, abs_neg, abs_of_pos (Real.exp_pos _)]; exact Real.exp_pos _)
    heven).2.1 (fun _ _ => hsc.convexOn) ⟨0, by omega, hsc⟩).2 hfix
