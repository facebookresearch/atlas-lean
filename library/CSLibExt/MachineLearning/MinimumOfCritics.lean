/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# The minimum of several critics: mean for one action and exceedance probability for many

How often does a maximum of noisy estimates exceed the true value? A common cure keeps $m$
critics $Q_1, \dots, Q_m$, noisy estimates of the values $q(a)$ of the actions $a$, and uses the
clipped target $\max_a \min_k Q_k(a)$. Is it pessimistic?

* **Never above a single critic.** For all real numbers $Q_k(a)$, with finitely many critics and
  actions, the maximum and the minimum over an empty set being $0$, $\max_a \min_k Q_k(a) \le \min_k
  \max_a Q_k(a) \le \max_a Q_k(a)$ for every critic $k$.
* **One action.** For two integrable critics $X$ and $Y$ with the same mean $\mu$, with no
  independence needed, $\mathbb{E} \min(X, Y) = \mu - \mathbb{E}|X - Y|/2 \le \mu$, with equality
  exactly when the two critics agree almost surely.
* **Many actions.** If the $mn$ values $Q_k(a)$ of $m \ge 1$ critics at $n \ge 1$ actions are
  measurable and independent, all actions have the same true value $q$, and each critic is above $q$
  with probability $p$, then the clipped target is above $q$ with probability $1 - (1 - p^m)^n$.
  This probability lies between $1 - e^{-n p^m}$ and $n p^m$. For $p = 1/2$ it is at most $1/2$ when
  $2n \le 2^m$.
* **Example.** Under the many-action assumptions with two critics, three actions and $p = 1/2$, the
  clipped target exceeds the true value with probability $1 - (3/4)^3 = 37/64 > 1/2$.

## Main statements

* `clippedTarget_le_criticTarget`: the clipped target is never above a single critic's target.
* `integral_min_eq`: the expected minimum of two critics with the same mean.
* `measureReal_max_min_gt`: the probability that the clipped target is above the true value.

## Proof

* **Single critic.** $\min_{k'} Q_{k'}(a) \le Q_k(a) \le \max_{a'} Q_k(a')$ for all $a$ and $k$.
* **One action.** $\min(x, y) = (x + y)/2 - |x - y|/2$; the expectation of $|X - Y|$ vanishes
  exactly when $X = Y$ almost surely.
* **Many actions.** The clipped target is above $q$ exactly when at some action every critic is
  above $q$. With $E_{k,a}$ the event that the $k$-th critic is above $q$ at $a$, an induction on a
  set $s$ of actions shows that, for every set $T$ of pairs whose actions are outside $s$, the
  probability that all $E_{k,a}$ with $(k, a) \in T$ occur and that at every action of $s$ some
  critic is at most $q$ is $p^{|T|} (1 - p^m)^{|s|}$. The bounds follow from
  $1 - nx \le (1 - x)^n \le e^{-nx}$ for $0 \le x \le 1$.

## References

* S. Fujimoto, H. van Hoof and D. Meger, *Addressing Function Approximation Error in Actor-Critic
  Methods*, ICML 2018 (not read; unverified).
* Q. Lan, Y. Pan, A. Fyshe and M. White, *Maxmin Q-learning: Controlling the Estimation Bias of
  Q-learning*, ICLR 2020 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.MinimumOfCritics

variable {κ α Ω : Type*} [Fintype κ] [Fintype α] [MeasurableSpace Ω]

/-! ### The event that every critic is above the true value at one action -/

omit [Fintype α] in
-- With independent events of probability `p`, the probability that a given family of them all
-- occur, and that at each action of `s` some event of that action fails, is
-- `p ^ |T| (1 - p ^ m) ^ |s|`.
private theorem measureReal_inter_compl {P : Measure Ω} [IsProbabilityMeasure P]
    (E : κ × α → Set Ω) (hE : ∀ j, MeasurableSet (E j)) (p : ℝ)
    (hprod : ∀ T : Finset (κ × α), P.real (⋂ j ∈ T, E j) = p ^ T.card) :
    ∀ s : Finset α, ∀ T : Finset (κ × α), (∀ j ∈ T, j.2 ∉ s) →
      P.real ((⋂ j ∈ T, E j) ∩ ⋂ a ∈ s, (⋂ k, E (k, a))ᶜ) =
        p ^ T.card * (1 - p ^ Fintype.card κ) ^ s.card := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro T _
    simp [hprod T]
  | insert b s hb ih =>
    intro T hT
    set X := (⋂ j ∈ T, E j) ∩ ⋂ a ∈ s, (⋂ k, E (k, a))ᶜ with hX
    set T' := T ∪ Finset.univ ×ˢ {b} with hT'def
    have hdisj : Disjoint T (Finset.univ ×ˢ {b}) := by
      refine Finset.disjoint_left.2 fun j hj hj' ↦ hT j hj ?_
      rw [(Finset.mem_singleton.1 (Finset.mem_product.1 hj').2)]
      exact Finset.mem_insert_self _ _
    have hcard : T'.card = T.card + Fintype.card κ := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_univ,
        Finset.card_singleton, mul_one]
    have hT' : ∀ j ∈ T', j.2 ∉ s := by
      intro j hj
      rcases Finset.mem_union.1 hj with h | h
      · exact fun hs ↦ hT j h (Finset.mem_insert_of_mem hs)
      · rw [Finset.mem_singleton.1 (Finset.mem_product.1 h).2]
        exact hb
    have hTs : ∀ j ∈ T, j.2 ∉ s := fun j hj hs ↦ hT j hj (Finset.mem_insert_of_mem hs)
    have hset1 : (⋂ j ∈ T, E j) ∩ ⋂ a ∈ insert b s, (⋂ k, E (k, a))ᶜ = X \ ⋂ k, E (k, b) := by
      ext ω
      simp only [hX, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff, Set.mem_compl_iff,
        Finset.mem_insert, forall_eq_or_imp]
      tauto
    have hset2 : X ∩ ⋂ k, E (k, b) = (⋂ j ∈ T', E j) ∩ ⋂ a ∈ s, (⋂ k, E (k, a))ᶜ := by
      ext ω
      simp only [hX, hT'def, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun j hj ↦ ?_, h2⟩
        rcases hj with hj | hj
        · exact h1 j hj
        · obtain ⟨k, a⟩ := j
          simp only at hj
          subst hj
          exact h3 k
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun j hj ↦ h1 j (Or.inl hj), h2⟩, fun k ↦ h1 (k, b) (Or.inr rfl)⟩
    have hA : MeasurableSet (⋂ k, E (k, b)) := MeasurableSet.iInter fun k ↦ hE _
    have h := measureReal_inter_add_sdiff (μ := P) (s := X) hA
    rw [hset2, ih T' hT', ih T hTs, hcard] at h
    rw [hset1, Finset.card_insert_of_notMem hb, pow_succ, pow_add] at *
    linear_combination h

/-! ### The theorems -/

omit [Fintype κ] [Fintype α] [MeasurableSpace Ω] in
/-- **The clipped target is never above the target of a single critic.** Let $A$ be a finite set of
actions, $K$ a finite set of critics and $Q_k(a)$ a real number for every critic $k$ and action $a$;
the maximum and minimum over an empty set are $0$. Then:

1. $\max_a \min_k Q_k(a) \le \min_k \max_a Q_k(a)$;
2. $\min_{k'} \max_a Q_{k'}(a) \le \max_a Q_k(a)$ for every critic $k$.

Source: The two-critic minimum is used by S. Fujimoto, H. van Hoof and D. Meger, *Addressing
Function Approximation Error in Actor-Critic Methods*, ICML 2018 (not read; unverified). The maximum
over actions of the minimum over critics is the target of Q. Lan, Y. Pan, A. Fyshe and M. White,
*Maxmin Q-learning: Controlling the Estimation Bias of Q-learning*, ICLR 2020 (not read;
unverified). The comparison here is the elementary max–min inequality with the stated empty-set
convention. -/
theorem clippedTarget_le_criticTarget [Finite κ] [Finite α] (Q : κ → α → ℝ) :
    (⨆ a, ⨅ k, Q k a) ≤ ⨅ k, ⨆ a, Q k a ∧ ∀ k, (⨅ k', ⨆ a, Q k' a) ≤ ⨆ a, Q k a := by
  refine ⟨?_, fun k ↦ ciInf_le (Set.finite_range _).bddBelow k⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  refine le_ciInf fun k ↦ ciSup_le fun a ↦ ?_
  exact (ciInf_le (Set.finite_range _).bddBelow k).trans
    (le_ciSup (Set.finite_range (Q k)).bddAbove a)

omit [Fintype κ] [Fintype α] in
/-- **The expected minimum of two critics with the same mean.** Let $X$ and $Y$ be integrable real
random variables on a measure space, with the same integral $\mu$; no independence is assumed. Then:

1. $\mathbb{E} \min(X, Y) = \mu - \mathbb{E}|X - Y|/2$;
2. $\mathbb{E} \min(X, Y) \le \mu$;
3. equality $\mathbb{E} \min(X, Y) = \mu$ holds exactly when $X = Y$ almost everywhere: the two
   critics agree almost surely.

Source: derived here. The minimum of two critics as a target against overestimation is from S.
Fujimoto, H. van Hoof and D. Meger, *Addressing Function Approximation Error in Actor-Critic
Methods*, ICML 2018 (not read; unverified). -/
theorem integral_min_eq {P : Measure Ω} {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY : Integrable Y P) (hXY : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P) :
    ∫ ω, min (X ω) (Y ω) ∂P = ∫ ω, X ω ∂P - (∫ ω, |X ω - Y ω| ∂P) / 2 ∧
    ∫ ω, min (X ω) (Y ω) ∂P ≤ ∫ ω, X ω ∂P ∧
    (∫ ω, min (X ω) (Y ω) ∂P = ∫ ω, X ω ∂P ↔ X =ᵐ[P] Y) := by
  have hpt : ∀ ω, min (X ω) (Y ω) = (X ω + Y ω) / 2 - |X ω - Y ω| / 2 := fun ω ↦ by
    rcases le_total (X ω) (Y ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
      ring
  have habs : Integrable (fun ω ↦ |X ω - Y ω|) P := (hX.sub hY).abs
  have hmin : ∫ ω, min (X ω) (Y ω) ∂P = ∫ ω, X ω ∂P - (∫ ω, |X ω - Y ω| ∂P) / 2 := by
    simp_rw [hpt]
    have h1 : Integrable (fun ω ↦ (X ω + Y ω) / 2) P := (hX.add hY).div_const 2
    rw [integral_sub h1 (habs.div_const 2), integral_div, integral_div, integral_add hX hY, ← hXY]
    ring
  have hnn : 0 ≤ ∫ ω, |X ω - Y ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
  refine ⟨hmin, by rw [hmin]; linarith, ?_⟩
  rw [hmin]
  constructor
  · intro h
    have h0 : ∫ ω, |X ω - Y ω| ∂P = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ abs_nonneg _) habs).1 h0
    filter_upwards [hae] with ω hω
    simpa [sub_eq_zero] using hω
  · intro h
    have h0 : ∫ ω, |X ω - Y ω| ∂P = 0 := by
      rw [integral_congr_ae (h.mono fun ω hω ↦ by simp [hω] :
        (fun ω ↦ |X ω - Y ω|) =ᵐ[P] fun _ ↦ (0 : ℝ))]
      simp
    rw [h0]
    ring

/-- **The probability that the clipped target is above the true value.** Let $K$ be a nonempty
finite set of $m$ critics, $A$ a nonempty finite set of $n$ actions, and $Q_k(a)$, for $k \in K$ and
$a \in A$, real random variables that are measurable and independent. Let $q$ be the common true
value of all actions and assume that each critic is above it with the same probability $p$:
$\mathbb{P}(Q_k(a) > q) = p$ for all $k$ and $a$. Let $\Pi = \mathbb{P}(\max_a \min_k Q_k(a) > q)$
be the probability that the clipped target is above the true value. Then:

1. $\Pi = 1 - (1 - p^m)^n$;
2. $\Pi \ge 1 - e^{-n p^m}$;
3. $\Pi \le n p^m$;
4. if $p = 1/2$ and $2n \le 2^m$, then $\Pi \le 1/2$: a number of critics of order $\log_2 n$ keeps
   the probability of overestimation at most $1/2$.

Source: for $p = 1/2$, item 1 is the upper-tail probability, one minus the value at the true value
of the distribution function $(1 - (1 - F)^N)^M$ of the max–min target over $M$ actions and $N$
critics with independent uniform errors at equal action values, in the proof of Theorem 1 of Q. Lan,
Y. Pan, A. Fyshe and M. White, *Maxmin Q-learning: Controlling the Estimation Bias of Q-learning*,
ICLR 2020 (not read; unverified). Derived here: item 1 under a common exceedance probability $p$ and
the bounds of items 2 to 4, with their proofs. -/
theorem measureReal_max_min_gt [Nonempty κ] [Nonempty α] {P : Measure Ω}
    (Q : κ → α → Ω → ℝ) (hQ : ∀ k a, Measurable (Q k a))
    (hind : iIndepFun (fun ka : κ × α ↦ Q ka.1 ka.2) P) (q p : ℝ)
    (hp : ∀ k a, P.real {ω | q < Q k a ω} = p) :
    P.real {ω | q < ⨆ a, ⨅ k, Q k a ω} = 1 - (1 - p ^ Fintype.card κ) ^ Fintype.card α ∧
    1 - Real.exp (-(Fintype.card α * p ^ Fintype.card κ)) ≤
      P.real {ω | q < ⨆ a, ⨅ k, Q k a ω} ∧
    P.real {ω | q < ⨆ a, ⨅ k, Q k a ω} ≤ Fintype.card α * p ^ Fintype.card κ ∧
    (p = 1 / 2 → 2 * Fintype.card α ≤ 2 ^ Fintype.card κ →
      P.real {ω | q < ⨆ a, ⨅ k, Q k a ω} ≤ 1 / 2) := by
  classical
  have := hind.isProbabilityMeasure
  set m := Fintype.card κ with hm
  set n := Fintype.card α with hn
  set E : κ × α → Set Ω := fun j ↦ (fun ka : κ × α ↦ Q ka.1 ka.2) j ⁻¹' Set.Ioi q with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j ↦ hQ j.1 j.2 measurableSet_Ioi
  have hEp : ∀ j, P.real (E j) = p := fun j ↦ hp j.1 j.2
  have hprod : ∀ T : Finset (κ × α), P.real (⋂ j ∈ T, E j) = p ^ T.card := by
    intro T
    have h := hind.measure_inter_preimage_eq_mul T (sets := fun _ ↦ Set.Ioi q)
      (fun _ _ ↦ measurableSet_Ioi)
    rw [measureReal_def, h, ENNReal.toReal_prod]
    simp only [← measureReal_def]
    rw [Finset.prod_congr rfl fun j _ ↦ hEp j, Finset.prod_const]
  -- the event is the complement of: at every action some critic is at most `q`
  have hevent : {ω | q < ⨆ a, ⨅ k, Q k a ω} =
      (⋂ a ∈ (Finset.univ : Finset α), (⋂ k, E (k, a))ᶜ)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, Finset.mem_univ,
      forall_const, not_forall, not_exists, not_not, hE, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a ↦ ⨅ k, Q k a ω)
      refine ⟨a, fun k ↦ ?_⟩
      have h' : q < ⨅ k, Q k a ω := by rw [ha]; exact h
      exact h'.trans_le (ciInf_le (Set.finite_range _).bddBelow k)
    · rintro ⟨a, ha⟩
      obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ Q k a ω)
      have h' : q < ⨅ k, Q k a ω := by rw [← hk]; exact ha k
      exact h'.trans_le (le_ciSup (f := fun a ↦ ⨅ k, Q k a ω) (Set.finite_range _).bddAbove a)
  have hmeas : MeasurableSet (⋂ a ∈ (Finset.univ : Finset α), (⋂ k, E (k, a))ᶜ) :=
    Finset.measurableSet_biInter _ fun a _ ↦ (MeasurableSet.iInter fun k ↦ hEm _).compl
  have hall := measureReal_inter_compl E hEm p hprod Finset.univ ∅ (by simp)
  simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.univ_inter,
    Finset.card_empty, pow_zero, one_mul, Finset.card_univ] at hall
  have hformula : P.real {ω | q < ⨆ a, ⨅ k, Q k a ω} = 1 - (1 - p ^ m) ^ n := by
    rw [hevent, probReal_compl_eq_one_sub hmeas, hall]
  -- bounds
  have hp0 : 0 ≤ p := by rw [← hEp (Classical.arbitrary _)]; exact measureReal_nonneg
  have hp1 : p ≤ 1 := by rw [← hEp (Classical.arbitrary _)]; exact measureReal_le_one
  have hx0 : 0 ≤ p ^ m := pow_nonneg hp0 m
  have hx1 : p ^ m ≤ 1 := pow_le_one₀ hp0 hp1
  have hupper : 1 - (1 - p ^ m) ^ n ≤ n * p ^ m := by
    have h := one_add_mul_le_pow (a := -p ^ m) (by linarith) n
    rw [← sub_eq_add_neg] at h
    linarith
  have hlower : 1 - Real.exp (-(n * p ^ m)) ≤ 1 - (1 - p ^ m) ^ n := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - p ^ m) (Real.one_sub_le_exp_neg _) n
    rw [← Real.exp_nat_mul, mul_neg] at h
    linarith
  refine ⟨hformula, hformula ▸ hlower, hformula ▸ hupper, fun hp2 hmn ↦ ?_⟩
  rw [hformula]
  refine hupper.trans ?_
  have h2 : (2 : ℝ) * n ≤ 2 ^ m := by exact_mod_cast hmn
  rw [hp2, one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
  linarith

end Cslib.MachineLearning.MinimumOfCritics
