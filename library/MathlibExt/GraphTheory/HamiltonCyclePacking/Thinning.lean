/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import Mathlib.Analysis.SpecialFunctions.Exp

import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import Mathlib.Tactic

/-!
# Random subsets of random sets
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Sampling first at rate `ρ` and then within the sample at rate `q` gives the same expectations
as sampling at rate `ρ q`. -/
theorem ex_thin (ρ q : ℝ) (E : Finset α) : ∀ f : Finset α → ℝ,
    ex E ρ (fun D => ex D q f) = ex E (ρ * q) f := by
  classical
  induction E using Finset.induction_on with
  | empty => intro f; simp [ex]
  | insert e E he ih =>
    intro f
    rw [ex_insert he, ex_insert he]
    have h1 : ex E ρ (fun D => ex (insert e D) q f) =
        ex E ρ fun D => q * ex D q (fun S => f (insert e S)) + (1 - q) * ex D q f :=
      ex_congr fun D hD => ex_insert (fun h => he (hD h)) f
    rw [h1, ex_add, ex_const_mul, ex_const_mul, ih, ih]
    ring

/-- Sampling at rate `ρ` and removing a subsample of rate `q` gives the same expectations as
sampling at rate `ρ (1 - q)`. -/
theorem ex_thin_sdiff (ρ q : ℝ) (E : Finset α) : ∀ f : Finset α → ℝ,
    ex E ρ (fun D => ex D q fun S => f (D \ S)) = ex E (ρ * (1 - q)) f := by
  induction E using Finset.induction_on with
  | empty => intro f; simp [ex]
  | insert e E he ih =>
    intro f
    rw [ex_insert he, ex_insert he]
    have h1 : ex E ρ (fun D => ex (insert e D) q fun S => f (insert e D \ S)) =
        ex E ρ fun D => q * ex D q (fun S => f (D \ S)) +
          (1 - q) * ex D q (fun S => f (insert e (D \ S))) := by
      refine ex_congr fun D hD => ?_
      have he' : e ∉ D := fun h => he (hD h)
      rw [ex_insert he']
      congr 2
      · refine ex_congr fun S hS => ?_
        congr 1
        rw [insert_sdiff_insert, sdiff_insert_of_notMem he']
      · refine ex_congr fun S hS => ?_
        rw [insert_sdiff_of_notMem _ fun h => he' (hS h)]
    rw [h1, ex_add, ex_const_mul, ex_const_mul, ih fun S => f (insert e S), ih f]
    ring

/-- For `ρ, q ∈ [0, 1]`, failure to split a rate-`ρ` sample into parts avoiding `A` and `B` has
probability at most the sum of their probabilities at rates `ρ q` and `ρ (1 - q)` respectively. -/
theorem pr_no_split_le {ρ q : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (E : Finset α)
    (A B : Finset α → Prop) :
    pr E ρ (fun D => ¬ ∃ S ⊆ D, ¬ A S ∧ ¬ B (D \ S)) ≤ pr E (ρ * q) A + pr E (ρ * (1 - q)) B := by
  classical
  have h2 : pr E (ρ * q) A + pr E (ρ * (1 - q)) B =
      ex E ρ fun D => pr D q A + pr D q fun S => B (D \ S) := by
    rw [ex_add, pr_eq_ex, pr_eq_ex (A := B), ← ex_thin, ← ex_thin_sdiff]
    congr 1
    · exact ex_congr fun D _ => by rw [pr_eq_ex]
    · exact ex_congr fun D _ => by rw [pr_eq_ex]
  rw [h2, pr_eq_ex]
  refine ex_mono h0 h1 fun D _ => ?_
  have h3 : 0 ≤ pr D q A := pr_nonneg q0 q1
  have h4 : 0 ≤ pr D q fun S => B (D \ S) := pr_nonneg q0 q1
  by_cases h : ¬ ∃ S ⊆ D, ¬ A S ∧ ¬ B (D \ S)
  · rw [ite_eq_left h]
    push Not at h
    have h5 : (1 : ℝ) = pr D q fun S => A S ∨ B (D \ S) := by
      rw [← pr_true (E := D) (ρ := q)]
      refine pr_congr fun S hS => ⟨fun _ => ?_, fun _ => trivial⟩
      by_cases hA : A S
      · exact .inl hA
      · exact .inr (h S hS hA)
    rw [h5]
    exact pr_or_le q0 q1
  · rw [ite_eq_right h]; linarith

/-- For `0 < ρ ≤ 1` and a family `F` of subsets of `E` of size at least `m > 0`, the probability of
selecting fewer than half the expected number from some member is at most
`2 * #F * exp (-ρ m / 16)`. -/
theorem pr_lower_family {E : Finset α} {ρ m : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (F : Finset (Finset α)) (hF : ∀ T ∈ F, T ⊆ E) (hm : ∀ T ∈ F, m ≤ #T) (hm0 : 0 < m) :
    pr E ρ (fun S => ∃ T ∈ F, (#(S ∩ T) : ℝ) < ρ / 2 * #T) ≤
      #F * (2 * Real.exp (-(ρ * m / 16))) := by
  refine (pr_exists_le _ _ h0.le h1).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun T hT => ?_
  have hT0 : (0 : ℝ) < #T := hm0.trans_le (hm T hT)
  have hM : 0 < ρ * #T := by positivity
  refine le_trans (pr_mono h0.le h1 (B := fun S => ρ * #T / 2 ≤ |(#(S ∩ T) : ℝ) - ρ * #T|)
    fun S _ h => ?_) ((pr_card_deviation (hF T hT) h0.le h1 hM le_rfl (by positivity)
      (by linarith)).trans ?_)
  · rw [le_abs]; right; linarith
  · have h2 : (ρ * #T / 2) ^ 2 / (4 * (ρ * #T)) = ρ * #T / 16 := by field_simp; ring
    rw [h2]
    have h3 : ρ * m ≤ ρ * #T := by gcongr; exact hm T hT
    gcongr

/-- For a product sample of rate `ρ ∈ [0, 1]`, failure to admit a decreasing chain with good
successive differences and good last set has probability at most the sum of the corresponding
failure probabilities at the halved rates. -/
theorem pr_no_chain_le (E : Finset α) (BadR : Finset α → Prop) : ∀ (J : ℕ)
    (Bad : ℕ → Finset α → Prop) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
    pr E ρ (fun G => ¬ ∃ U : ℕ → Finset α, U 0 = G ∧
      (∀ i < J, U (i + 1) ⊆ U i ∧ ¬ Bad i (U i \ U (i + 1))) ∧ ¬ BadR (U J)) ≤
      ∑ i ∈ range J, pr E (ρ / 2 ^ (i + 1)) (Bad i) + pr E (ρ / 2 ^ J) BadR := by
  intro J
  induction J with
  | zero =>
    intro Bad ρ h0 h1
    simp only [range_zero, sum_empty, zero_add, pow_zero, div_one]
    refine pr_mono h0 h1 fun G _ h => ?_
    by_contra hB
    exact h ⟨fun _ => G, rfl, by simp, hB⟩
  | succ J ih =>
    intro Bad ρ h0 h1
    have h2 := ih (fun i => Bad (i + 1)) (ρ / 2) (by linarith) (by linarith)
    have h3 := pr_no_split_le h0 h1 (q := 1 / 2) (by norm_num) (by norm_num) E
      (fun S => ¬ ∃ U : ℕ → Finset α, U 0 = S ∧
        (∀ i < J, U (i + 1) ⊆ U i ∧ ¬ Bad (i + 1) (U i \ U (i + 1))) ∧ ¬ BadR (U J)) (Bad 0)
    have e1 : ρ * (1 / 2) = ρ / 2 := by ring
    have e2 : ρ * (1 - 1 / 2) = ρ / 2 := by ring
    rw [e1, e2] at h3
    refine le_trans (pr_mono h0 h1 fun G _ h => ?_) (h3.trans ?_)
    · rintro ⟨S, hSG, hS, hB⟩
      rw [not_not] at hS
      obtain ⟨U, u1, u2, u3⟩ := hS
      refine h ⟨fun i => if i = 0 then G else U (i - 1), by simp, fun i hi => ?_, by simpa using u3⟩
      cases i with
      | zero => simpa [u1] using ⟨hSG, hB⟩
      | succ i =>
        have := u2 i (by omega)
        simpa using this
    · rw [sum_range_succ']
      have e3 : ∀ i : ℕ, ρ / 2 / 2 ^ (i + 1) = ρ / 2 ^ (i + 1 + 1) := fun i => by
        rw [pow_succ 2 (i + 1)]; field_simp
      have e4 : ρ / 2 / 2 ^ J = ρ / 2 ^ (J + 1) := by rw [pow_succ]; field_simp
      simp only [e3, e4] at h2
      have e5 : ρ / 2 ^ (0 + 1) = ρ / 2 := by norm_num
      rw [e5]
      linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
