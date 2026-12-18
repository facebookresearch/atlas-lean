/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.AlternatingOfferWageBargaining
import Mathlib.Tactic

/-!
# Tests for market equilibrium with alternating-offer wage bargaining

A bargaining game over a unit surplus: the worker gets `E(w) = w`, the firm `J(w) = 1 - w`, and
breakdown gives both `0`. For `δ ∈ [0, 1]` and cutoffs `a ≤ b` in `[0, 1]` with `a = (1 - δ) b` and
`1 - b = (1 - δ) (1 - a)`, the stationary strategies in which the firm offers `a` and accepts
demands up to `b`, and the worker demands `b` and accepts offers from `a`, form a subgame perfect
equilibrium that agrees on `a` at once. For `δ ∈ (0, 1)`, the cutoffs `a = (1 - δ) / (2 - δ)` and
`b = 1 / (2 - δ)` qualify, and `a` tends to `1/2` as `δ` tends to `0`, so every firm paying `1/2`
meets the market-equilibrium condition. Under the assumptions of `IsMarketEquilibrium`, it is that
condition for the values of the economy.
-/

namespace DomainsTest.Economics.Labor.AlternatingOfferWageBargaining

open Domains.Economics.Labor.AlternatingOfferWageBargaining MeasureTheory Set

-- The length of the history after `n` further proposals.
theorem length_play (f : FirmStrategy) (g : WorkerStrategy) (h : List ℝ) (n : ℕ) :
    (play f g h n).length = h.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [play, ih, Nat.add_assoc]

-- The firm offers `a` and accepts demands up to `b`.
noncomputable def firmCutoff (a b : ℝ) : FirmStrategy :=
  ⟨fun _ => a, fun _ w => decide (w ≤ b)⟩

-- The worker demands `b` and accepts offers from `a`.
noncomputable def workerCutoff (a b : ℝ) : WorkerStrategy :=
  ⟨fun _ w => decide (a ≤ w), fun _ => b⟩

theorem firmCutoff_offer (a b : ℝ) (h : List ℝ) : (firmCutoff a b).offer h = a := rfl

theorem firmCutoff_accept (a b : ℝ) (h : List ℝ) (w : ℝ) :
    (firmCutoff a b).accept h w = decide (w ≤ b) := rfl

theorem workerCutoff_accept (a b : ℝ) (h : List ℝ) (w : ℝ) :
    (workerCutoff a b).accept h w = decide (a ≤ w) := rfl

theorem workerCutoff_demand (a b : ℝ) (h : List ℝ) : (workerCutoff a b).demand h = b := rfl

-- The payoff of the firm.
def surplusJ (w : ℝ) : ℝ := 1 - w

-- `c x ≤ y` for `c ∈ [0, 1]`, `x ≤ y` and `0 ≤ y`.
theorem mul_le_of_le {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hxy : x ≤ y) (hy : 0 ≤ y) :
    c * x ≤ y := by
  rcases le_total x 0 with hx | hx
  · nlinarith
  · nlinarith

-- A history of odd length after one of even length, and conversely.
theorem even_length_append (h : List ℝ) (w : ℝ) :
    Even (h ++ [w]).length ↔ ¬ Even h.length := by
  simp [Nat.even_add_one]

-- An odd number of steps is a successor.
theorem exists_succ_of_not_even {n : ℕ} (hn : ¬ Even n) : ∃ m, n = m + 1 := by
  rcases n with _ | m
  · exact absurd ⟨0, rfl⟩ hn
  · exact ⟨m, rfl⟩

section Cutoffs

variable {δ a b : ℝ}

-- The hypotheses on the cutoffs.
structure Cutoffs (δ a b : ℝ) : Prop where
  δ_nonneg : 0 ≤ δ
  δ_le_one : δ ≤ 1
  a_eq : a = (1 - δ) * b
  b_eq : 1 - b = (1 - δ) * (1 - a)
  a_nonneg : 0 ≤ a
  a_le_b : a ≤ b
  b_le_one : b ≤ 1

theorem Cutoffs.pow_nonneg (hc : Cutoffs δ a b) (n : ℕ) : 0 ≤ (1 - δ) ^ n :=
  _root_.pow_nonneg (by linarith [hc.δ_le_one]) n

theorem Cutoffs.pow_le_one (hc : Cutoffs δ a b) (n : ℕ) : (1 - δ) ^ n ≤ 1 :=
  pow_le_one₀ (by linarith [hc.δ_le_one]) (by linarith [hc.δ_nonneg])

-- `(1 - δ)^(m + 1) x ≤ (1 - δ) y` for `x ≤ y` and `0 ≤ y`.
theorem Cutoffs.pow_succ_mul_le (hc : Cutoffs δ a b) (m : ℕ) {x y : ℝ} (hxy : x ≤ y)
    (hy : 0 ≤ y) : (1 - δ) ^ (m + 1) * x ≤ (1 - δ) * y := by
  calc (1 - δ) ^ (m + 1) * x = (1 - δ) * ((1 - δ) ^ m * x) := by ring
    _ ≤ (1 - δ) * y := mul_le_mul_of_nonneg_left
        (mul_le_of_le (hc.pow_nonneg m) (hc.pow_le_one m) hxy hy) (by linarith [hc.δ_le_one])

-- The proposal at the `n`-th step after `h` against the worker's cutoffs, and its acceptance.
theorem proposal_play_workerCutoff (f : FirmStrategy) (h : List ℝ) (n : ℕ) :
    proposal f (workerCutoff a b) (play f (workerCutoff a b) h n) =
      if Even (h.length + n) then f.offer (play f (workerCutoff a b) h n) else b := by
  simp only [proposal, length_play, workerCutoff_demand]

theorem acceptedAt_workerCutoff {f : FirmStrategy} {h : List ℝ} {n : ℕ}
    (hn : AcceptedAt f (workerCutoff a b) h n) (heven : Even (h.length + n)) :
    a ≤ proposal f (workerCutoff a b) (play f (workerCutoff a b) h n) := by
  have := hn
  simp only [AcceptedAt, accepts, length_play, heven, ↓reduceIte, workerCutoff_accept,
    decide_eq_true_eq] at this
  exact this

-- The proposal at the `n`-th step after `h` against the firm's cutoffs, and its acceptance.
theorem proposal_play_firmCutoff (g : WorkerStrategy) (h : List ℝ) (n : ℕ) :
    proposal (firmCutoff a b) g (play (firmCutoff a b) g h n) =
      if Even (h.length + n) then a else g.demand (play (firmCutoff a b) g h n) := by
  simp only [proposal, length_play, firmCutoff_offer]

theorem acceptedAt_firmCutoff {g : WorkerStrategy} {h : List ℝ} {n : ℕ}
    (hn : AcceptedAt (firmCutoff a b) g h n) (hodd : ¬ Even (h.length + n)) :
    proposal (firmCutoff a b) g (play (firmCutoff a b) g h n) ≤ b := by
  have := hn
  simp only [AcceptedAt, accepts, length_play, hodd, ↓reduceIte, firmCutoff_accept,
    decide_eq_true_eq] at this
  exact this

-- The firm's payoff is at most `T` when `0 ≤ T` and every acceptance gives at most `T`.
theorem payoffs_snd_le {E : ℝ → ℝ} {U : ℝ} {J : ℝ → ℝ} {f : FirmStrategy} {g : WorkerStrategy}
    {h : List ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hfirst : ∀ n, AcceptedAt f g h n → (1 - δ) ^ n * J (proposal f g (play f g h n)) ≤ T) :
    (payoffs E U J δ f g h).2 ≤ T := by
  classical
  by_cases hK : ∃ n, AcceptedAt f g h n
  · rw [payoffs_of_first (Nat.find_spec hK) fun m hm => Nat.find_min hK hm]
    exact hfirst _ (Nat.find_spec hK)
  · push Not at hK
    rw [payoffs_of_forall_not hK]
    exact hT

-- The worker's payoff with `U = 0` is at most `T` when `0 ≤ T` and every acceptance gives at most
-- `T`.
theorem payoffs_fst_le {E : ℝ → ℝ} {J : ℝ → ℝ} {f : FirmStrategy} {g : WorkerStrategy}
    {h : List ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hfirst : ∀ n, AcceptedAt f g h n → (1 - δ) ^ n * E (proposal f g (play f g h n)) ≤ T) :
    (payoffs E 0 J δ f g h).1 ≤ T := by
  classical
  by_cases hK : ∃ n, AcceptedAt f g h n
  · rw [payoffs_of_first (Nat.find_spec hK) fun m hm => Nat.find_min hK hm]
    simpa using hfirst _ (Nat.find_spec hK)
  · push Not at hK
    rw [payoffs_of_forall_not hK]
    exact hT

-- The values of the firm and of the worker after a history, by who proposes.
noncomputable def firmValue (a b : ℝ) (h : List ℝ) : ℝ := if Even h.length then 1 - a else 1 - b

noncomputable def workerValue (a b : ℝ) (h : List ℝ) : ℝ := if Even h.length then a else b

-- On the equilibrium path the proposal is accepted at once.
theorem acceptedAt_zero (h : List ℝ) : AcceptedAt (firmCutoff a b) (workerCutoff a b) h 0 := by
  by_cases he : Even h.length <;>
    simp [AcceptedAt, play, accepts, proposal, he, firmCutoff_offer, firmCutoff_accept,
      workerCutoff_accept, workerCutoff_demand]

theorem payoffs_cutoff (h : List ℝ) :
    payoffs id 0 surplusJ δ (firmCutoff a b) (workerCutoff a b) h =
      (workerValue a b h, firmValue a b h) := by
  rw [payoffs_of_first (n := 0) (acceptedAt_zero h) fun m hm => absurd hm (Nat.not_lt_zero m)]
  by_cases he : Even h.length <;>
    simp [play, proposal, he, firmCutoff_offer, workerCutoff_demand, workerValue, firmValue,
      surplusJ]

-- No strategy of the firm does better than its cutoffs, after any history.
theorem firm_payoff_le (hc : Cutoffs δ a b) (f : FirmStrategy) (h : List ℝ) :
    (payoffs id 0 surplusJ δ f (workerCutoff a b) h).2 ≤ firmValue a b h := by
  have hb1 := hc.b_le_one
  have hab := hc.a_le_b
  refine payoffs_snd_le (by unfold firmValue; split_ifs <;> linarith) fun n hn => ?_
  by_cases hL : Even (h.length + n)
  · have ha := acceptedAt_workerCutoff hn hL
    revert ha
    rw [proposal_play_workerCutoff]
    simp only [hL, ↓reduceIte]
    generalize f.offer (play f (workerCutoff a b) h n) = p
    intro ha
    unfold firmValue surplusJ
    by_cases he : Even h.length
    · simp only [he, ↓reduceIte]
      exact mul_le_of_le (hc.pow_nonneg n) (hc.pow_le_one n) (by linarith) (by linarith)
    · simp only [he, ↓reduceIte]
      obtain ⟨m, rfl⟩ := exists_succ_of_not_even fun hn' => he ((Nat.even_add.1 hL).2 hn')
      rw [hc.b_eq]
      exact hc.pow_succ_mul_le m (by linarith) (by linarith)
  · rw [proposal_play_workerCutoff]
    simp only [hL, ↓reduceIte]
    unfold firmValue surplusJ
    split_ifs
    · exact mul_le_of_le (hc.pow_nonneg n) (hc.pow_le_one n) (by linarith) (by linarith)
    · exact mul_le_of_le (hc.pow_nonneg n) (hc.pow_le_one n) le_rfl (by linarith)

-- No strategy of the worker does better than her cutoffs, after any history.
theorem worker_payoff_le (hc : Cutoffs δ a b) (g : WorkerStrategy) (h : List ℝ) :
    (payoffs id 0 surplusJ δ (firmCutoff a b) g h).1 ≤ workerValue a b h := by
  have hab := hc.a_le_b
  have ha0 := hc.a_nonneg
  refine payoffs_fst_le (by unfold workerValue; split_ifs <;> linarith) fun n hn => ?_
  by_cases hL : Even (h.length + n)
  · rw [proposal_play_firmCutoff]
    simp only [hL, ↓reduceIte, id]
    unfold workerValue
    split_ifs
    · exact mul_le_of_le (hc.pow_nonneg n) (hc.pow_le_one n) le_rfl ha0
    · exact mul_le_of_le (hc.pow_nonneg n) (hc.pow_le_one n) hab (by linarith)
  · have hb := acceptedAt_firmCutoff hn hL
    revert hb
    rw [proposal_play_firmCutoff]
    simp only [hL, ↓reduceIte, id]
    generalize g.demand (play (firmCutoff a b) g h n) = p
    intro hb
    unfold workerValue
    by_cases he : Even h.length
    · simp only [he, ↓reduceIte]
      obtain ⟨m, rfl⟩ := exists_succ_of_not_even fun hn' =>
        hL (Nat.even_add.2 ⟨fun _ => hn', fun _ => he⟩)
      rw [hc.a_eq]
      exact hc.pow_succ_mul_le m hb (by linarith)
    · simp only [he, ↓reduceIte]
      exact mul_le_of_le (hc.pow_nonneg n) (hc.pow_le_one n) hb (by linarith)

-- The cutoff strategies form a subgame perfect equilibrium.
theorem isSubgamePerfect_cutoff (hc : Cutoffs δ a b) :
    IsSubgamePerfect id 0 surplusJ δ (firmCutoff a b) (workerCutoff a b) := by
  have hδ1 := hc.δ_le_one
  have hab := hc.a_le_b
  refine isSubgamePerfect_iff.2 ⟨fun h f => ?_, fun h g => ?_, fun h w f => ?_, fun h w g => ?_⟩
  · rw [payoffs_cutoff]
    exact firm_payoff_le hc f h
  · rw [payoffs_cutoff]
    exact worker_payoff_le hc g h
  · have hnext := firm_payoff_le hc f (h ++ [w])
    unfold responsePayoffs
    rw [payoffs_cutoff]
    by_cases he : Even h.length
    · have hlen : ¬ Even (h ++ [w]).length := by rw [even_length_append]; exact not_not.2 he
      simp only [firmValue, hlen, ↓reduceIte] at hnext ⊢
      simp only [accepts, he, ↓reduceIte, workerCutoff_accept]
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left hnext (by linarith)
    · have hlen : Even (h ++ [w]).length := (even_length_append h w).2 he
      simp only [firmValue, hlen, ↓reduceIte] at hnext ⊢
      simp only [accepts, he, ↓reduceIte, firmCutoff_accept, surplusJ]
      have hb := hc.b_eq
      by_cases hw : w ≤ b
      · simp only [hw, decide_true, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · nlinarith [mul_le_mul_of_nonneg_left hnext (show 0 ≤ 1 - δ by linarith)]
      · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
        push Not at hw
        split_ifs
        · nlinarith
        · exact mul_le_mul_of_nonneg_left hnext (by linarith)
  · have hnext := worker_payoff_le hc g (h ++ [w])
    unfold responsePayoffs
    rw [payoffs_cutoff]
    by_cases he : Even h.length
    · have hlen : ¬ Even (h ++ [w]).length := by rw [even_length_append]; exact not_not.2 he
      simp only [workerValue, hlen, ↓reduceIte] at hnext ⊢
      simp only [accepts, he, ↓reduceIte, workerCutoff_accept, mul_zero, zero_add, id]
      have ha := hc.a_eq
      by_cases hw : a ≤ w
      · simp only [hw, decide_true, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · nlinarith [mul_le_mul_of_nonneg_left hnext (show 0 ≤ 1 - δ by linarith)]
      · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
        push Not at hw
        split_ifs
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_left hnext (show 0 ≤ 1 - δ by linarith)]
    · have hlen : Even (h ++ [w]).length := (even_length_append h w).2 he
      simp only [workerValue, hlen, ↓reduceIte] at hnext ⊢
      simp only [accepts, he, ↓reduceIte, firmCutoff_accept, mul_zero, zero_add]
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left hnext (by linarith)

-- They agree on `a` at once.
theorem agreesOn_cutoff : AgreesOn (firmCutoff a b) (workerCutoff a b) a :=
  ⟨0, acceptedAt_zero [], fun m hm => absurd hm (Nat.not_lt_zero m), by
    simp [play, proposal, firmCutoff_offer]⟩

end Cutoffs

-- For `δ ∈ (0, 1)`, the cutoffs `(1 - δ) / (2 - δ)` and `1 / (2 - δ)` qualify.
theorem cutoffs_of_mem {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    Cutoffs δ ((1 - δ) / (2 - δ)) (1 / (2 - δ)) := by
  have h2 : 0 < 2 - δ := by linarith
  refine ⟨h0.le, h1.le, by field_simp, by field_simp; ring, div_nonneg (by linarith) h2.le,
    div_le_div_of_nonneg_right (by linarith) h2.le, ?_⟩
  rw [div_le_one h2]
  linarith

-- Every firm paying `1/2` meets the market-equilibrium condition for the unit surplus.
example : IsMarketEquilibriumGiven 1 (fun _ => 1 / 2) id 0 surplusJ := by
  intro ε hε j _
  set δ := min (1 / 2) ε with hδ
  have h0 : 0 < δ := lt_min (by norm_num) hε
  have h1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδε : δ ≤ ε := min_le_right _ _
  refine ⟨δ, h0, h1, firmCutoff ((1 - δ) / (2 - δ)) (1 / (2 - δ)),
    workerCutoff ((1 - δ) / (2 - δ)) (1 / (2 - δ)), isSubgamePerfect_cutoff (cutoffs_of_mem h0 h1),
    (1 - δ) / (2 - δ), agreesOn_cutoff, ?_⟩
  have h2 : 0 < 2 - δ := by linarith
  have hval : (1 - δ) / (2 - δ) - 1 / 2 = -(δ / (2 * (2 - δ))) := by
    field_simp
    ring
  rw [hval, abs_neg, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

-- Under the assumptions of `IsMarketEquilibrium`, it is the market-equilibrium condition for the
-- values of the economy.
example (v r s lam x z wMin wMax : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam) (W : ℝ → ℝ)
    [IsProbabilityMeasure (wageLaw v W)] (hSupport : wageLaw v W (Icc wMin wMax)ᶜ = 0) :
    IsMarketEquilibrium v r s lam x z wMin wMax hr hs hlam W hSupport ↔
      ∀ ε > 0, ∀ j ∈ Icc 0 v, ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ (f : FirmStrategy) (g : WorkerStrategy),
        IsSubgamePerfect
          (Domains.Economics.Labor.OnTheJobSearch.onTheJobSearchValues r s lam x z wMin wMax hr hs
            hlam (wageLaw v W) hSupport).1
          (Domains.Economics.Labor.OnTheJobSearch.onTheJobSearchValues r s lam x z wMin wMax hr hs
            hlam (wageLaw v W) hSupport).2.1
          (Domains.Economics.Labor.OnTheJobSearch.onTheJobSearchValues r s lam x z wMin wMax hr hs
            hlam (wageLaw v W) hSupport).2.2.1 δ f g ∧
        ∃ w, AgreesOn f g w ∧ |w - W j| < ε :=
  Iff.rfl

end DomainsTest.Economics.Labor.AlternatingOfferWageBargaining
