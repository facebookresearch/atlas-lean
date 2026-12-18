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
`b = 1 / (2 - δ)` qualify. For `δ = 2/3` the cutoff equilibrium agrees on `1/4`, so every firm
paying `1/4` meets the page's market-equilibrium condition, which asks for one breakdown
probability. `a` tends to `1/2` as `δ` tends to `0`, so every firm paying `1/2` meets the source's
stronger condition, which asks for every small enough breakdown probability, and hence the page's.

Conversely, for `δ ∈ (0, 1)` every subgame perfect equilibrium of that game gives the worker at
least `1 / (2 - δ)` after every history at which she proposes, so every agreed wage is at least
`(1 - δ) / (2 - δ)`. Hence every firm paying `1/4` does not meet the source's condition.

Inside the page's setting, with `v = r = s = λ = x = 1`, `z = 0` and wages in `[1, 3]`, every firm
paying `2`, above output, is not a market equilibrium: the firm can secure `0` by offering `1`, so
no agreed wage gives it a negative value. Under the assumptions of `IsMarketEquilibrium`, it is the
market-equilibrium condition for the values of the economy.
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

-- `(1 - δ)^(m + 1) x ≤ (1 - δ) y` for `x ≤ y` and `0 ≤ y`.
theorem Cutoffs.pow_succ_mul_le (hc : Cutoffs δ a b) (m : ℕ) {x y : ℝ} (hxy : x ≤ y)
    (hy : 0 ≤ y) : (1 - δ) ^ (m + 1) * x ≤ (1 - δ) * y := by
  calc (1 - δ) ^ (m + 1) * x = (1 - δ) * ((1 - δ) ^ m * x) := by ring
    _ ≤ (1 - δ) * y := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hxy (pow_nonneg (sub_nonneg.2 hc.δ_le_one) m)).trans
          (mul_le_of_le_one_left hy (pow_le_one₀ (sub_nonneg.2 hc.δ_le_one)
            (sub_le_self 1 hc.δ_nonneg)))) (sub_nonneg.2 hc.δ_le_one)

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
  have hp0 : 0 ≤ (1 - δ) ^ n := pow_nonneg (sub_nonneg.2 hc.δ_le_one) n
  have hp1 : (1 - δ) ^ n ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 hc.δ_le_one) (sub_le_self 1 hc.δ_nonneg)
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
      exact (mul_le_mul_of_nonneg_left (by linarith) hp0).trans
        (mul_le_of_le_one_left (by linarith) hp1)
    · simp only [he, ↓reduceIte]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by
        rintro rfl
        exact he (by simpa using hL))
      rw [hc.b_eq]
      exact hc.pow_succ_mul_le m (by linarith) (by linarith)
  · rw [proposal_play_workerCutoff]
    simp only [hL, ↓reduceIte]
    unfold firmValue surplusJ
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (by linarith) hp0).trans
        (mul_le_of_le_one_left (by linarith) hp1)
    · exact (mul_le_mul_of_nonneg_left le_rfl hp0).trans (mul_le_of_le_one_left (by linarith) hp1)

-- No strategy of the worker does better than her cutoffs, after any history.
theorem worker_payoff_le (hc : Cutoffs δ a b) (g : WorkerStrategy) (h : List ℝ) :
    (payoffs id 0 surplusJ δ (firmCutoff a b) g h).1 ≤ workerValue a b h := by
  have hab := hc.a_le_b
  have ha0 := hc.a_nonneg
  refine payoffs_fst_le (by unfold workerValue; split_ifs <;> linarith) fun n hn => ?_
  have hp0 : 0 ≤ (1 - δ) ^ n := pow_nonneg (sub_nonneg.2 hc.δ_le_one) n
  have hp1 : (1 - δ) ^ n ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 hc.δ_le_one) (sub_le_self 1 hc.δ_nonneg)
  by_cases hL : Even (h.length + n)
  · rw [proposal_play_firmCutoff]
    simp only [hL, ↓reduceIte, id]
    unfold workerValue
    split_ifs
    · exact (mul_le_mul_of_nonneg_left le_rfl hp0).trans (mul_le_of_le_one_left ha0 hp1)
    · exact (mul_le_mul_of_nonneg_left hab hp0).trans (mul_le_of_le_one_left (by linarith) hp1)
  · have hb := acceptedAt_firmCutoff hn hL
    revert hb
    rw [proposal_play_firmCutoff]
    simp only [hL, ↓reduceIte, id]
    generalize g.demand (play (firmCutoff a b) g h n) = p
    intro hb
    unfold workerValue
    by_cases he : Even h.length
    · simp only [he, ↓reduceIte]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by
        rintro rfl
        exact hL (by simpa using he))
      rw [hc.a_eq]
      exact hc.pow_succ_mul_le m hb (by linarith)
    · simp only [he, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left hb hp0).trans (mul_le_of_le_one_left (by linarith) hp1)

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
    · have hlen : ¬ Even (h ++ [w]).length := by
        rw [List.length_append, List.length_singleton, Nat.even_add_one, not_not]
        exact he
      simp only [firmValue, hlen, ↓reduceIte] at hnext ⊢
      simp only [accepts, he, ↓reduceIte, workerCutoff_accept]
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left hnext (by linarith)
    · have hlen : Even (h ++ [w]).length := by
        rw [List.length_append, List.length_singleton, Nat.even_add_one]
        exact he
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
    · have hlen : ¬ Even (h ++ [w]).length := by
        rw [List.length_append, List.length_singleton, Nat.even_add_one, not_not]
        exact he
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
    · have hlen : Even (h ++ [w]).length := by
        rw [List.length_append, List.length_singleton, Nat.even_add_one]
        exact he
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

-- The source's condition implies the page's.
theorem isMarketEquilibriumGiven_of_isSmallBreakdown {v : ℝ} {W E : ℝ → ℝ} {U : ℝ} {J : ℝ → ℝ}
    (h : IsSmallBreakdownMarketEquilibriumGiven v W E U J) :
    IsMarketEquilibriumGiven v W E U J := by
  intro ε hε j hj
  obtain ⟨δ₀, hδ₀, hall⟩ := h ε hε j hj
  exact ⟨min (δ₀ / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩,
    hall _ (lt_min (by linarith) (by norm_num)) ((min_le_left _ _).trans_lt (by linarith))⟩

-- Every firm paying `1/4` meets the page's market-equilibrium condition for the unit surplus: the
-- cutoff equilibrium for the breakdown probability `2/3` agrees on `1/4`.
example : IsMarketEquilibriumGiven 1 (fun _ => 1 / 4) id 0 surplusJ := by
  intro ε hε j _
  have hc := cutoffs_of_mem (δ := 2 / 3) (by norm_num) (by norm_num)
  have hval : (1 - (2 / 3 : ℝ)) / (2 - 2 / 3) = 1 / 4 := by norm_num
  refine ⟨2 / 3, ⟨by norm_num, by norm_num⟩, _, _, isSubgamePerfect_cutoff hc, _,
    agreesOn_cutoff, ?_⟩
  rw [hval, sub_self, abs_zero]
  exact hε

-- Every firm paying `1/2` meets the source's condition for the unit surplus.
theorem isSmallBreakdown_half :
    IsSmallBreakdownMarketEquilibriumGiven 1 (fun _ => 1 / 2) id 0 surplusJ := by
  intro ε hε j _
  refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun δ h0 hδ => ?_⟩
  have h1 : δ < 1 := hδ.trans_le ((min_le_left _ _).trans (by norm_num))
  have hδε : δ ≤ ε := hδ.le.trans (min_le_right _ _)
  refine ⟨firmCutoff ((1 - δ) / (2 - δ)) (1 / (2 - δ)),
    workerCutoff ((1 - δ) / (2 - δ)) (1 / (2 - δ)), isSubgamePerfect_cutoff (cutoffs_of_mem h0 h1),
    (1 - δ) / (2 - δ), agreesOn_cutoff, ?_⟩
  have h2 : 0 < 2 - δ := by linarith
  have hval : (1 - δ) / (2 - δ) - 1 / 2 = -(δ / (2 * (2 - δ))) := by
    field_simp
    ring
  rw [hval, abs_neg, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

-- So every firm paying `1/2` meets the page's condition too.
example : IsMarketEquilibriumGiven 1 (fun _ => 1 / 2) id 0 surplusJ :=
  isMarketEquilibriumGiven_of_isSmallBreakdown isSmallBreakdown_half

/-! ### Every equilibrium of the unit game agrees on a wage of at least `(1 - δ) / (2 - δ)` -/

section Bounds

variable {E : ℝ → ℝ} {U : ℝ} {J : ℝ → ℝ} {δ : ℝ} {f : FirmStrategy} {g : WorkerStrategy}

-- One further step of play.
theorem play_succ' (f : FirmStrategy) (g : WorkerStrategy) (h : List ℝ) (n : ℕ) :
    play f g h (n + 1) = play f g (h ++ [proposal f g h]) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show play f g h (n + 1) ++ [proposal f g (play f g h (n + 1))] = _
    rw [ih]
    rfl

theorem acceptedAt_succ_iff {h : List ℝ} {n : ℕ} :
    AcceptedAt f g h (n + 1) ↔ AcceptedAt f g (h ++ [proposal f g h]) n := by
  simp only [AcceptedAt, play_succ']

-- The payoffs when the first proposal after `h` is accepted.
theorem payoffs_of_acceptedAt_zero {h : List ℝ} (h0 : AcceptedAt f g h 0) :
    payoffs E U J δ f g h = (E (proposal f g h), J (proposal f g h)) := by
  rw [payoffs_of_first h0 fun m hm => absurd hm (Nat.not_lt_zero m)]
  simp [play]

-- The payoffs when the first proposal after `h` is rejected.
theorem payoffs_of_not_acceptedAt_zero {h : List ℝ} (h0 : ¬ AcceptedAt f g h 0) :
    payoffs E U J δ f g h =
      (δ * U + (1 - δ) * (payoffs E U J δ f g (h ++ [proposal f g h])).1,
        (1 - δ) * (payoffs E U J δ f g (h ++ [proposal f g h])).2) := by
  classical
  by_cases hK : ∃ n, AcceptedAt f g (h ++ [proposal f g h]) n
  · have hK1 : AcceptedAt f g h (Nat.find hK + 1) := acceptedAt_succ_iff.2 (Nat.find_spec hK)
    have hmin : ∀ m < Nat.find hK + 1, ¬ AcceptedAt f g h m := by
      intro m hm
      rcases m with _ | m
      · exact h0
      · rw [acceptedAt_succ_iff]
        exact Nat.find_min hK (by omega)
    rw [payoffs_of_first hK1 hmin,
      payoffs_of_first (Nat.find_spec hK) fun m hm => Nat.find_min hK hm, play_succ']
    simp only [Prod.mk.injEq]
    constructor <;> ring
  · push Not at hK
    have hnone : ∀ n, ¬ AcceptedAt f g h n := by
      intro n
      rcases n with _ | n
      · exact h0
      · rw [acceptedAt_succ_iff]
        exact hK n
    rw [payoffs_of_forall_not hnone, payoffs_of_forall_not hK]
    simp only [Prod.mk.injEq]
    constructor <;> ring

-- The payoffs after `h` do not depend on the worker's actions at histories shorter than `h`.
theorem payoffs_congr_worker {g' : WorkerStrategy} {L : ℕ}
    (hacc : ∀ x : List ℝ, L ≤ x.length → g'.accept x = g.accept x)
    (hdem : ∀ x : List ℝ, L ≤ x.length → g'.demand x = g.demand x) {h : List ℝ}
    (hL : L ≤ h.length) : payoffs E U J δ f g' h = payoffs E U J δ f g h := by
  classical
  have hprop : ∀ x : List ℝ, L ≤ x.length → proposal f g' x = proposal f g x := by
    intro x hx
    simp only [proposal, hdem x hx]
  have hplay : ∀ n, play f g' h n = play f g h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [play, ih]
      rw [hprop _ (by rw [length_play]; omega)]
  have hacc' : ∀ n, AcceptedAt f g' h n ↔ AcceptedAt f g h n := by
    intro n
    have hx : L ≤ (play f g h n).length := by rw [length_play]; omega
    simp only [AcceptedAt, hplay n, hprop _ hx, accepts, hacc _ hx]
  by_cases hK : ∃ n, AcceptedAt f g h n
  · have hK' : AcceptedAt f g' h (Nat.find hK) := (hacc' _).2 (Nat.find_spec hK)
    rw [payoffs_of_first hK' fun m hm => (hacc' m).not.2 (Nat.find_min hK hm),
      payoffs_of_first (Nat.find_spec hK) fun m hm => Nat.find_min hK hm, hplay,
      hprop _ (by rw [length_play]; omega)]
  · push Not at hK
    rw [payoffs_of_forall_not hK, payoffs_of_forall_not fun n hn => hK n ((hacc' n).1 hn)]

-- In the unit game the two payoffs add up to at most `1`.
theorem payoffs_add_le_one (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : FirmStrategy) (g : WorkerStrategy)
    (h : List ℝ) :
    (payoffs id 0 surplusJ δ f g h).1 + (payoffs id 0 surplusJ δ f g h).2 ≤ 1 := by
  classical
  by_cases hK : ∃ n, AcceptedAt f g h n
  · rw [payoffs_of_first (Nat.find_spec hK) fun m hm => Nat.find_min hK hm]
    have hp := pow_le_one₀ (n := Nat.find hK) (by linarith : (0 : ℝ) ≤ 1 - δ) (by linarith)
    simp only [mul_zero, zero_add, id, surplusJ]
    linarith [show ∀ c p : ℝ, c * p + c * (1 - p) = c from fun c p => by ring]
  · push Not at hK
    rw [payoffs_of_forall_not hK]
    norm_num

-- The worker who rejects every offer and demands `1`.
def workerReject : WorkerStrategy := ⟨fun _ _ => false, fun _ => 1⟩

-- Against any strategy of the firm, it gives the worker a nonnegative payoff in the unit game.
theorem payoffs_workerReject_nonneg (hδ1 : δ ≤ 1) (f : FirmStrategy) (h : List ℝ) :
    0 ≤ (payoffs id 0 surplusJ δ f workerReject h).1 := by
  classical
  by_cases hK : ∃ n, AcceptedAt f workerReject h n
  · have hacc := Nat.find_spec hK
    rw [payoffs_of_first hacc fun m hm => Nat.find_min hK hm]
    have hodd : ¬ Even (play f workerReject h (Nat.find hK)).length := by
      intro he
      simp only [AcceptedAt, accepts, he, ↓reduceIte] at hacc
      exact absurd hacc (by simp [workerReject])
    have hp : proposal f workerReject (play f workerReject h (Nat.find hK)) = 1 := by
      simp only [proposal, hodd, ↓reduceIte]
      rfl
    rw [hp]
    simp only [mul_zero, zero_add, id, mul_one]
    exact pow_nonneg (by linarith) _
  · push Not at hK
    rw [payoffs_of_forall_not hK]

-- The worker's equilibrium payoff is nonnegative after every history.
theorem worker_payoff_nonneg (hδ1 : δ ≤ 1) (hsp : IsSubgamePerfect id 0 surplusJ δ f g)
    (h : List ℝ) : 0 ≤ (payoffs id 0 surplusJ δ f g h).1 :=
  (payoffs_workerReject_nonneg hδ1 f h).trans ((isSubgamePerfect_iff.1 hsp).2.1 h workerReject)

-- The worker's strategy `g` changed to reject the offer `w` after the history `h`.
noncomputable def rejectAt (g : WorkerStrategy) (h : List ℝ) (w : ℝ) : WorkerStrategy := by
  classical
  exact ⟨fun x y => if x = h ∧ y = w then false else g.accept x y, g.demand⟩

-- The firm's strategy `f` changed to accept the demand `d` after the history `h`.
noncomputable def acceptAt (f : FirmStrategy) (h : List ℝ) (d : ℝ) : FirmStrategy := by
  classical
  exact ⟨f.offer, fun x y => if x = h ∧ y = d then true else f.accept x y⟩

-- The worker's strategy `g` changed to demand `d` after the history `h`.
noncomputable def demandAt (g : WorkerStrategy) (h : List ℝ) (d : ℝ) : WorkerStrategy := by
  classical
  exact ⟨g.accept, fun x => if x = h then d else g.demand x⟩

-- A worker who accepts the offer `w` after a history of even length gets at least what rejecting
-- it would give her.
theorem le_of_worker_accepts (hsp : IsSubgamePerfect id 0 surplusJ δ f g) {h : List ℝ}
    (he : Even h.length) {w : ℝ} (hacc : g.accept h w = true) :
    (1 - δ) * (payoffs id 0 surplusJ δ f g (h ++ [w])).1 ≤ w := by
  classical
  have hcongr : payoffs id 0 surplusJ δ f (rejectAt g h w) (h ++ [w]) =
      payoffs id 0 surplusJ δ f g (h ++ [w]) := by
    refine payoffs_congr_worker (g := g) (g' := rejectAt g h w) (L := h.length + 1) (h := h ++ [w])
      (fun x hx => ?_) (fun x _ => rfl) (by simp)
    funext y
    have hxh : x ≠ h := fun hxh => by rw [hxh] at hx; omega
    simp only [rejectAt, hxh, false_and, ↓reduceIte]
  have key := (isSubgamePerfect_iff.1 hsp).2.2.2 h w (rejectAt g h w)
  unfold responsePayoffs at key
  have h1 : accepts f (rejectAt g h w) h w = false := by
    simp only [accepts, he, ↓reduceIte, rejectAt, and_self]
  have h2 : accepts f g h w = true := by simp only [accepts, he, ↓reduceIte, hacc]
  rw [h1, h2, hcongr] at key
  simpa using key

-- A firm that rejects the demand `d` after a history of odd length gets at least `J(d)`.
theorem le_of_firm_rejects (hsp : IsSubgamePerfect id 0 surplusJ δ f g) {h : List ℝ}
    (ho : ¬ Even h.length) {d : ℝ} (hrej : f.accept h d = false) :
    1 - d ≤ (1 - δ) * (payoffs id 0 surplusJ δ f g (h ++ [d])).2 := by
  classical
  have key := (isSubgamePerfect_iff.1 hsp).2.2.1 h d (acceptAt f h d)
  unfold responsePayoffs at key
  have h1 : accepts (acceptAt f h d) g h d = true := by
    simp only [accepts, ho, ↓reduceIte, acceptAt, and_self]
  have h2 : accepts f g h d = false := by simp only [accepts, ho, ↓reduceIte, hrej]
  rw [h1, h2] at key
  simpa [surplusJ] using key

-- The least payoff of the worker after the histories at which she proposes, and the greatest
-- payoff of the firm after those at which it proposes.
noncomputable def workerLow (δ : ℝ) (f : FirmStrategy) (g : WorkerStrategy) : ℝ :=
  sInf ((fun h => (payoffs id 0 surplusJ δ f g h).1) '' {h : List ℝ | ¬ Even h.length})

noncomputable def firmHigh (δ : ℝ) (f : FirmStrategy) (g : WorkerStrategy) : ℝ :=
  sSup ((fun h => (payoffs id 0 surplusJ δ f g h).2) '' {h : List ℝ | Even h.length})

theorem bddBelow_worker (hsp : IsSubgamePerfect id 0 surplusJ δ f g) (hδ1 : δ < 1) :
    BddBelow ((fun h => (payoffs id 0 surplusJ δ f g h).1) '' {h : List ℝ | ¬ Even h.length}) :=
  ⟨0, by rintro _ ⟨h, -, rfl⟩; exact worker_payoff_nonneg hδ1.le hsp h⟩

theorem bddAbove_firm (hsp : IsSubgamePerfect id 0 surplusJ δ f g) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    BddAbove ((fun h => (payoffs id 0 surplusJ δ f g h).2) '' {h : List ℝ | Even h.length}) :=
  ⟨1, by
    rintro _ ⟨h, -, rfl⟩
    linarith [payoffs_add_le_one hδ0.le hδ1.le f g h, worker_payoff_nonneg hδ1.le hsp h]⟩

theorem workerLow_nonneg (hsp : IsSubgamePerfect id 0 surplusJ δ f g) (hδ1 : δ < 1) :
    0 ≤ workerLow δ f g :=
  le_csInf ⟨_, [0], by simp, rfl⟩ (by
    rintro _ ⟨h, -, rfl⟩
    exact worker_payoff_nonneg hδ1.le hsp h)

-- The worker gets at least `1 - (1 - δ) M` when she proposes, `M` being `firmHigh`: any demand
-- below it is accepted.
theorem one_sub_mul_firmHigh_le (hsp : IsSubgamePerfect id 0 surplusJ δ f g) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (h : List ℝ) (ho : ¬ Even h.length) :
    1 - (1 - δ) * firmHigh δ f g ≤ (payoffs id 0 surplusJ δ f g h).1 := by
  classical
  by_contra hlt
  push Not at hlt
  set M := firmHigh δ f g
  set d := ((payoffs id 0 surplusJ δ f g h).1 + (1 - (1 - δ) * M)) / 2 with hd
  have hacc : f.accept h d = true := by
    by_contra hrej
    have key := le_of_firm_rejects hsp ho (by simpa using hrej)
    have hle : (payoffs id 0 surplusJ δ f g (h ++ [d])).2 ≤ M :=
      le_csSup (bddAbove_firm hsp hδ0 hδ1) ⟨h ++ [d], by
        show Even (h ++ [d]).length
        rw [List.length_append, List.length_singleton, Nat.even_add_one]
        exact ho, rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 1 - δ by linarith)]
  have hprop : proposal f (demandAt g h d) h = d := by
    simp only [proposal, ho, ↓reduceIte, demandAt]
  have h0 : AcceptedAt f (demandAt g h d) h 0 := by
    simp only [AcceptedAt, play, hprop, accepts, ho, ↓reduceIte]
    exact hacc
  have key := (isSubgamePerfect_iff.1 hsp).2.1 h (demandAt g h d)
  rw [payoffs_of_acceptedAt_zero h0, hprop] at key
  simp only [id] at key
  linarith

-- The firm gets at most `1 - (1 - δ) m` when it proposes, `m` being `workerLow`.
theorem firm_le_one_sub_mul_workerLow (hsp : IsSubgamePerfect id 0 surplusJ δ f g) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (h : List ℝ) (he : Even h.length) :
    (payoffs id 0 surplusJ δ f g h).2 ≤ 1 - (1 - δ) * workerLow δ f g := by
  have hodd : ¬ Even (h ++ [proposal f g h]).length := by
    rw [List.length_append, List.length_singleton, Nat.even_add_one, not_not]
    exact he
  have hm : workerLow δ f g ≤ (payoffs id 0 surplusJ δ f g (h ++ [proposal f g h])).1 :=
    csInf_le (bddBelow_worker hsp hδ1) ⟨_, hodd, rfl⟩
  have hm' := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 1 - δ by linarith)
  by_cases h0 : AcceptedAt f g h 0
  · rw [payoffs_of_acceptedAt_zero h0]
    have hacc : g.accept h (proposal f g h) = true := by
      simpa [AcceptedAt, play, accepts, he] using h0
    have key := le_of_worker_accepts hsp he hacc
    simp only [surplusJ]
    linarith
  · rw [payoffs_of_not_acceptedAt_zero h0]
    have hsum := payoffs_add_le_one hδ0.le hδ1.le f g (h ++ [proposal f g h])
    have h1 := mul_le_mul_of_nonneg_left
      (show (payoffs id 0 surplusJ δ f g (h ++ [proposal f g h])).2 ≤ 1 - workerLow δ f g by
        linarith) (show (0 : ℝ) ≤ 1 - δ by linarith)
    nlinarith

-- Together: the worker gets at least `1 / (2 - δ)` whenever she proposes.
theorem one_div_le_workerLow (hsp : IsSubgamePerfect id 0 surplusJ δ f g) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 1 / (2 - δ) ≤ workerLow δ f g := by
  have h1 : 1 - (1 - δ) * firmHigh δ f g ≤ workerLow δ f g :=
    le_csInf ⟨_, [0], by simp, rfl⟩ (by
      rintro _ ⟨h, ho, rfl⟩
      exact one_sub_mul_firmHigh_le hsp hδ0 hδ1 h ho)
  have h2 : firmHigh δ f g ≤ 1 - (1 - δ) * workerLow δ f g :=
    csSup_le ⟨_, [], by simp, rfl⟩ (by
      rintro _ ⟨h, he, rfl⟩
      exact firm_le_one_sub_mul_workerLow hsp hδ0 hδ1 h he)
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - δ by linarith)
  have h4 : δ ≤ workerLow δ f g * δ * (2 - δ) := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  by_contra hlt
  push Not at hlt
  nlinarith [mul_lt_mul_of_pos_left hlt hδ0]

-- Every agreed wage is at least `(1 - δ) / (2 - δ)`.
theorem div_le_of_agreesOn (hsp : IsSubgamePerfect id 0 surplusJ δ f g) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {w : ℝ} (hw : AgreesOn f g w) : (1 - δ) / (2 - δ) ≤ w := by
  obtain ⟨n, hn, -, rfl⟩ := hw
  have hlow := one_div_le_workerLow hsp hδ0 hδ1
  have hm0 := workerLow_nonneg hsp hδ1
  have hfrac : (1 - δ) / (2 - δ) ≤ (1 - δ) * workerLow δ f g := by
    have h2 : (0 : ℝ) < 2 - δ := by linarith
    calc (1 - δ) / (2 - δ) = (1 - δ) * (1 / (2 - δ)) := by ring
      _ ≤ (1 - δ) * workerLow δ f g :=
        mul_le_mul_of_nonneg_left hlow (by linarith)
  by_cases he : Even (play f g [] n).length
  · have hacc : g.accept (play f g [] n) (proposal f g (play f g [] n)) = true := by
      simpa [AcceptedAt, accepts, he] using hn
    have key := le_of_worker_accepts hsp he hacc
    have hodd : ¬ Even (play f g [] n ++ [proposal f g (play f g [] n)]).length := by
      rw [List.length_append, List.length_singleton, Nat.even_add_one, not_not]
      exact he
    have hm : workerLow δ f g ≤
        (payoffs id 0 surplusJ δ f g (play f g [] n ++ [proposal f g (play f g [] n)])).1 :=
      csInf_le (bddBelow_worker hsp hδ1) ⟨_, hodd, rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 1 - δ by linarith)]
  · have h0 : AcceptedAt f g (play f g [] n) 0 := hn
    have hm : workerLow δ f g ≤ (payoffs id 0 surplusJ δ f g (play f g [] n)).1 :=
      csInf_le (bddBelow_worker hsp hδ1) ⟨_, he, rfl⟩
    rw [payoffs_of_acceptedAt_zero h0] at hm
    simp only [id] at hm
    nlinarith

end Bounds

-- Every firm paying `1/4` does not meet the source's condition for the unit surplus.
example : ¬ IsSmallBreakdownMarketEquilibriumGiven 1 (fun _ => 1 / 4) id 0 surplusJ := by
  intro hEq
  obtain ⟨δ₀, hδ₀, hall⟩ := hEq (1 / 8) (by norm_num) 0 ⟨le_rfl, zero_le_one⟩
  have h0 : 0 < min (δ₀ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hlt : min (δ₀ / 2) (1 / 4) < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hq : min (δ₀ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  obtain ⟨f, g, hsp, w, hw, hclose⟩ := hall _ h0 hlt
  have hge := div_le_of_agreesOn hsp h0 (by linarith) hw
  have hfrac : 3 / 7 ≤ (1 - min (δ₀ / 2) (1 / 4)) / (2 - min (δ₀ / 2) (1 / 4)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith [(abs_lt.1 hclose).2]

/-! ### Wages above output inside the page's setting -/

-- If `J c = 0`, every agreed wage of a subgame perfect equilibrium with `δ < 1` has `0 ≤ J w`:
-- the firm can offer `c` and reject every demand.
theorem nonneg_of_agreesOn {E : ℝ → ℝ} {U : ℝ} {J : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1) {c : ℝ}
    (hc : J c = 0) {f : FirmStrategy} {g : WorkerStrategy} (hsp : IsSubgamePerfect E U J δ f g)
    {w : ℝ} (hw : AgreesOn f g w) : 0 ≤ J w := by
  classical
  let f₀ : FirmStrategy := ⟨fun _ => c, fun _ _ => false⟩
  have hdev : (payoffs E U J δ f₀ g []).2 = 0 := by
    by_cases hK : ∃ n, AcceptedAt f₀ g [] n
    · have hacc := Nat.find_spec hK
      rw [payoffs_of_first hacc fun m hm => Nat.find_min hK hm]
      have heven : Even (play f₀ g [] (Nat.find hK)).length := by
        by_contra ho
        simp [AcceptedAt, accepts, ho, f₀] at hacc
      simp [proposal, heven, f₀, hc]
    · push Not at hK
      rw [payoffs_of_forall_not hK]
  have key := (isSubgamePerfect_iff.1 hsp).1 [] f₀
  obtain ⟨n, hn, hmin, rfl⟩ := hw
  rw [payoffs_of_first hn hmin, hdev] at key
  exact (mul_nonneg_iff_of_pos_left (pow_pos (by linarith) n)).1 key

-- Every firm paying `2` puts no mass outside `[1, 3]`.
theorem support_two : wageLaw 1 (fun _ => 2) (Icc 1 3)ᶜ = 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  rw [wageLaw, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h2 : (2 : ℝ) ∈ Icc 1 3 := ⟨by norm_num, by norm_num⟩
  simp [Set.indicator, h2]

-- With `v = r = s = λ = x = 1`, `z = 0` and wages in `[1, 3]`, every firm paying `2` is not a
-- market equilibrium.
example : ¬ IsMarketEquilibrium 1 1 1 1 1 0 1 3 one_pos one_pos one_pos one_pos one_pos
    (by norm_num) (fun _ => 2) measurable_const support_two := by
  intro hEq
  obtain ⟨δ, ⟨-, hq⟩, f, g, hsp, w, hw, hclose⟩ := hEq (1 / 2) (by norm_num) 0 ⟨le_rfl, zero_le_one⟩
  have := isProbabilityMeasure_wageLaw one_pos (fun _ : ℝ => (2 : ℝ))
  obtain ⟨-, -, -, -, -, hF, -, -, hJ⟩ :=
    (WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues 1 1 1 1 1 0 1 3 one_pos one_pos
      one_pos one_pos one_pos (by norm_num) (fun _ => 2) measurable_const (wageLaw 1 fun _ => 2)
      rfl support_two (ProbabilityTheory.cdf (wageLaw 1 fun _ => 2)) rfl).2.2.2
  have hrate : ∀ u : ℝ, 0 ≤ 1 - Function.leftLim (ProbabilityTheory.cdf (wageLaw 1 fun _ => 2)) u :=
    fun u => by rw [hF u]; linarith [measureReal_le_one (μ := wageLaw 1 fun _ => 2) (s := Iio u)]
  have hJc := hJ 1 ⟨le_rfl, by norm_num⟩
  have hc : (WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues 1 1 1 1 1 0 1 3 one_pos
      one_pos one_pos one_pos one_pos (by norm_num) (fun _ => 2) measurable_const
      (wageLaw 1 fun _ => 2) rfl support_two (ProbabilityTheory.cdf (wageLaw 1 fun _ => 2))
      rfl).2.2.1 1 = 0 := by
    nlinarith [hrate 1]
  have hpos := nonneg_of_agreesOn hq hc hsp hw
  have hw' := abs_lt.1 hclose
  have hJw := hJ w ⟨by linarith, by linarith⟩
  nlinarith [hrate w]

-- Under the assumptions of `IsMarketEquilibrium`, it is the market-equilibrium condition for the
-- values of the economy.
example (v r s lam x z wMin wMax : ℝ) (hv : 0 < v) (hr : 0 < r) (hs : 0 < s) (hlam : 0 < lam)
    (hz : z < x) (hBounds : wMin ≤ wMax) (W : ℝ → ℝ) (hW : Measurable W)
    (hSupport : wageLaw v W (Icc wMin wMax)ᶜ = 0) :
    haveI := isProbabilityMeasure_wageLaw hv W
    IsMarketEquilibrium v r s lam x z wMin wMax hv hr hs hlam hz hBounds W hW hSupport ↔
      ∀ ε > 0, ∀ j ∈ Icc 0 v, ∃ δ ∈ Ioo 0 1, ∃ (f : FirmStrategy) (g : WorkerStrategy),
          IsSubgamePerfect
            (WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues v r s lam x z wMin wMax
              hv hr hs hlam hz hBounds W hW (wageLaw v W) rfl hSupport
              (ProbabilityTheory.cdf (wageLaw v W)) rfl).1
            (WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues v r s lam x z wMin wMax
              hv hr hs hlam hz hBounds W hW (wageLaw v W) rfl hSupport
              (ProbabilityTheory.cdf (wageLaw v W)) rfl).2.1
            (WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues v r s lam x z wMin wMax
              hv hr hs hlam hz hBounds W hW (wageLaw v W) rfl hSupport
              (ProbabilityTheory.cdf (wageLaw v W)) rfl).2.2.1 δ f g ∧
          ∃ w, AgreesOn f g w ∧ |w - W j| < ε :=
  Iff.rfl

end DomainsTest.Economics.Labor.AlternatingOfferWageBargaining
