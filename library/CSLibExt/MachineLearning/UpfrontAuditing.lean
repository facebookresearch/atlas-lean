/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BernoulliMLE
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Auditing the first tasks against a model that may attack

An untrusted model performs $N$ tasks in a row, numbered $0, \dots, N - 1$, and a trusted auditor
can audit $k$ of them. The model, called red, keeps no state between tasks, so it attacks each task
independently with the same probability $p \in [0, 1]$. Its first attack is caught if the task is
audited, which ends the game in favor of the auditor; otherwise the attack succeeds and red wins. If
no task is attacked, the auditor wins as well. Which tasks should be audited? For an audit set $S$,
red's winning probability is $\sum_{t < N,\, t \notin S} p(1 - p)^t$; for every $p \in [0, 1]$ it is
least for the first $k$ tasks among all audit sets of at most $k$ tasks.

* `RedWins`, `redWinProb`: red's winning event for an attack pattern, and its probability under
  independent attacks with probability $p$ (`redWinProb_eq` computes it).
* `redWinProb_range_le`, `redWinProb_range`, `redWinProb_range_le_sum`: for $p \in [0, 1]$,
  auditing the first $k$ tasks gives red the least winning probability among all audit sets with
  at most $k$ tasks, $(1 - p)^k - (1 - p)^N$ when $k \le N$, and also among all laws on finitely
many such sets.
* `isGreatest_redWinProb_range`: for $0 < k < N$ and $c = k/N$, red's best winning probability
  against the first $k$ tasks is $(1 - c)\,c^{c/(1-c)}$, attained by the rate
  $1 - c^{1/(N - k)}$; it depends only on the fraction $c$.
* `sum_powersetCard_redWinProb`, `isGreatest_random_and_lt`: for $0 < N$ and $k \le N$, a uniformly
  random audit set of $k$ tasks gives red the winning probability
  $(1 - k/N)(1 - (1 - p)^N)$; for $0 < k < N$ the best attack rate against it is $p = 1$, with
  winning probability $1 - c$, which is strictly more than against the first $k$ tasks.

**Reading.** Against a model that attacks every task with the same probability, because it cannot
tell which task it is on, the auditor should audit at the start, and for $0 < k < N$ the guarantee
depends only on the audited fraction: auditing the first half of the
tasks leaves red at most $1/4$, a random half leaves red $1/2$. The model does not include attacks
that fail by themselves, a model that knows its position in the sequence, or audits that miss an
attack.

## References

* R. Greenblatt, B. Shlegeris, K. Sachan and F. Roger, *AI control: improving safety despite
  intentional subversion*, ICML 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.UpfrontAuditing

open Finset MathlibExt.Probability.Statistics.BernoulliMLE

/-- **Red's winning event.** For an attack pattern $\omega$ on the tasks $0, \dots, N - 1$ and an
audit set $S$, red, the attacking model, wins when some task $t$ is attacked, not audited, and no
earlier task is attacked: the first attack escapes the audit.

Source: in substance R. Greenblatt, B. Shlegeris, K. Sachan and F. Roger, *AI control: improving
safety despite intentional subversion*, ICML 2024. -/
def RedWins {N : ℕ} (S : Finset ℕ) (ω : Fin N → Bool) : Prop :=
  ∃ t : Fin N, ω t = true ∧ (t : ℕ) ∉ S ∧ ∀ s : Fin N, s < t → ω s = false

instance {N : ℕ} (S : Finset ℕ) : DecidablePred (RedWins (N := N) S) := fun ω => by
  unfold RedWins; infer_instance

/-- **Red's winning probability.** For an audit set $S$, the probability of red's winning event when
each of the $N$ tasks is attacked independently with probability $p$; the weight of an attack
pattern is its Bernoulli likelihood.

Source: in substance R. Greenblatt, B. Shlegeris, K. Sachan and F. Roger, *AI control: improving
safety despite intentional subversion*, ICML 2024, for the stateless attacker. -/
noncomputable def redWinProb (S : Finset ℕ) (p : ℝ) (N : ℕ) : ℝ :=
  ∑ ω : Fin N → Bool, bernoulliLikelihood ω p * if RedWins S ω then 1 else 0

-- Red wins after avoiding the audited tasks `A`: a general form of `RedWins` that shifts.
private def WinsAvoiding {N : ℕ} (A : ℕ → Prop) (ω : Fin N → Bool) : Prop :=
  ∃ t : Fin N, ω t = true ∧ ¬ A t ∧ ∀ s : Fin N, s < t → ω s = false

-- Whether red wins is decidable for decidable audits.
private instance {N : ℕ} (A : ℕ → Prop) [DecidablePred A] :
    DecidablePred (WinsAvoiding (N := N) A) := fun ω => by
  unfold WinsAvoiding; infer_instance

-- The first task decides, or red must win on the other tasks with shifted audits.
private theorem winsAvoiding_cons {n : ℕ} (A : ℕ → Prop) (b : Bool) (ω : Fin n → Bool) :
    WinsAvoiding A (Fin.cons b ω : Fin (n + 1) → Bool) ↔
      (b = true ∧ ¬ A 0) ∨ (b = false ∧ WinsAvoiding (fun t => A (t + 1)) ω) := by
  constructor
  · rintro ⟨t, ht, hA, hbefore⟩
    induction t using Fin.cases with
    | zero => exact Or.inl ⟨by simpa using ht, by simpa using hA⟩
    | succ s =>
      have hb : b = false := by simpa using hbefore 0 (Fin.succ_pos s)
      refine Or.inr ⟨hb, s, by simpa using ht, by simpa [Fin.val_succ] using hA, fun r hr => ?_⟩
      simpa using hbefore r.succ (Fin.succ_lt_succ_iff.2 hr)
  · rintro (⟨hb, hA⟩ | ⟨hb, s, ht, hA, hbefore⟩)
    · exact ⟨0, by simp [hb], by simpa using hA, fun s hs => absurd hs (Fin.not_lt_zero s)⟩
    · refine ⟨s.succ, by simpa using ht, by simpa [Fin.val_succ] using hA, fun r hr => ?_⟩
      induction r using Fin.cases with
      | zero => simp [hb]
      | succ r => simpa using hbefore r (Fin.succ_lt_succ_iff.1 hr)

-- The Bernoulli weights add up to one.
private theorem sum_bernoulliLikelihood (n : ℕ) (p : ℝ) :
    ∑ ω : Fin n → Bool, bernoulliLikelihood ω p = 1 := by
  simp only [bernoulliLikelihood]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b = true then p else 1 - p)]
  simp

-- The probability that red wins after avoiding `A` is the mass of the unaudited first attacks.
private theorem sum_winsAvoiding (p : ℝ) :
    ∀ (n : ℕ) (A : ℕ → Prop) [DecidablePred A],
      ∑ ω : Fin n → Bool, bernoulliLikelihood ω p * (if WinsAvoiding A ω then 1 else 0) =
        ∑ t ∈ range n, if A t then 0 else p * (1 - p) ^ t
  | 0, A, _ => by
    have h : ∀ ω : Fin 0 → Bool, ¬ WinsAvoiding A ω := fun ω ⟨t, _⟩ => t.elim0
    simp [h]
  | n + 1, A, _ => by
    have ih := sum_winsAvoiding p n (fun t => A (t + 1))
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, sum_range_succ']
    simp only [Fin.consEquiv_apply, bernoulliLikelihood, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, winsAvoiding_cons, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      true_and, false_and, or_false, false_or]
    simp only [bernoulliLikelihood] at ih
    rw [show (∑ x : Fin n → Bool, p * (∏ i, if x i = true then p else 1 - p) *
        (if ¬ A 0 then 1 else 0)) = (if A 0 then 0 else p) by
      simp only [mul_assoc, ← mul_sum, ← sum_mul]
      rw [show (∑ x : Fin n → Bool, ∏ i, if x i = true then p else 1 - p) = 1 from
        sum_bernoulliLikelihood n p]
      split_ifs <;> simp_all]
    rw [show (∑ x : Fin n → Bool, (1 - p) * (∏ i, if x i = true then p else 1 - p) *
        (if WinsAvoiding (fun t => A (t + 1)) x then 1 else 0)) =
        (1 - p) * ∑ t ∈ range n, if A (t + 1) then 0 else p * (1 - p) ^ t by
      rw [← ih, mul_sum]
      exact sum_congr rfl fun x _ => by ring]
    rw [mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    · simp

/-- **Red's winning probability is the mass of the unaudited first attacks.** For every audit set
$S$, every $p$ and every number of tasks $N$, red wins with probability
$\sum_{t < N,\, t \notin S} p(1 - p)^t$.

Source: derived here. -/
theorem redWinProb_eq (S : Finset ℕ) (p : ℝ) (N : ℕ) :
    redWinProb S p N = ∑ t ∈ range N, if t ∈ S then 0 else p * (1 - p) ^ t :=
  sum_winsAvoiding p N (· ∈ S)

/-! ### Auditing the first tasks -/

-- An antitone function adds up to at most its first values over a set of the same size.
private theorem sum_le_sum_range_card {g : ℕ → ℝ} (hg : Antitone g) (F : Finset ℕ) :
    ∑ t ∈ F, g t ≤ ∑ t ∈ range #F, g t := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert c F hlt ih =>
    have hc : c ∉ F := fun h => lt_irrefl c (hlt c h)
    have hcard : #F ≤ c := by
      calc #F ≤ #(range c) := card_le_card fun x hx => mem_range.2 (hlt x hx)
        _ = c := card_range c
    rw [sum_insert hc, card_insert_of_notMem hc, sum_range_succ, add_comm]
    exact add_le_add ih (hg hcard)

-- The red win probability is the total attack mass minus the audited part.
private theorem redWinProb_eq_sub (S : Finset ℕ) (p : ℝ) (N : ℕ) :
    redWinProb S p N = ∑ t ∈ range N, p * (1 - p) ^ t -
      ∑ t ∈ (range N).filter (· ∈ S), p * (1 - p) ^ t := by
  rw [redWinProb_eq, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by split_ifs <;> ring

/-- **Auditing the first tasks is best for the auditor.** For every attack probability
$p \in [0, 1]$, every number of tasks $N$ and every audit set $S$ with at most $k$ tasks, red's
winning probability against the first $k$ tasks is at most its winning probability against $S$.

Source: derived here. -/
theorem redWinProb_range_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {k N : ℕ} {S : Finset ℕ}
    (hS : #S ≤ k) : redWinProb (range k) p N ≤ redWinProb S p N := by
  have hg : Antitone fun t : ℕ => p * (1 - p) ^ t := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith [hp.2]) (by linarith [hp.1])
      hab) hp.1
  have hg0 : ∀ t : ℕ, 0 ≤ p * (1 - p) ^ t := fun t =>
    mul_nonneg hp.1 (pow_nonneg (by linarith [hp.2]) t)
  rw [redWinProb_eq_sub, redWinProb_eq_sub]
  have hrange : (range N).filter (· ∈ range k) = range (min k N) := by
    ext t; simp [and_comm]
  rw [hrange]
  have hcard : #((range N).filter (· ∈ S)) ≤ min k N := by
    refine le_min ((card_le_card fun t ht => (mem_filter.1 ht).2).trans hS) ?_
    exact (card_filter_le _ _).trans (card_range N).le
  have h1 := sum_le_sum_range_card hg ((range N).filter (· ∈ S))
  have h2 : ∑ t ∈ range #((range N).filter (· ∈ S)), p * (1 - p) ^ t ≤
      ∑ t ∈ range (min k N), p * (1 - p) ^ t :=
    sum_le_sum_of_subset_of_nonneg (range_mono hcard) fun t _ _ => hg0 t
  linarith

/-- **Red's winning probability against the first $k$ tasks.** For $k \le N$ and every $p$, it is
$(1 - p)^k - (1 - p)^N$.

Source: derived here. -/
theorem redWinProb_range {k N : ℕ} (hk : k ≤ N) (p : ℝ) :
    redWinProb (range k) p N = (1 - p) ^ k - (1 - p) ^ N := by
  induction N, hk using Nat.le_induction with
  | base =>
    rw [redWinProb_eq, sub_self]
    exact sum_eq_zero fun t ht => ite_eq_left ht
  | succ N hkN ih =>
    rw [redWinProb_eq, sum_range_succ, ← redWinProb_eq, ih, ite_eq_right (by simp; omega)]
    ring

/-- **No random audit scheme does better.** For every attack probability $p \in [0, 1]$ and every
law on finitely many audit sets with at most $k$ tasks each (nonnegative weights adding up to
$1$), red's winning probability against the first $k$ tasks is at most its mean winning
probability under the law.

Source: derived here. -/
theorem redWinProb_range_le_sum {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {k N : ℕ}
    (F : Finset (Finset ℕ)) (hF : ∀ S ∈ F, #S ≤ k) (w : Finset ℕ → ℝ)
    (hw0 : ∀ S ∈ F, 0 ≤ w S) (hw1 : ∑ S ∈ F, w S = 1) :
    redWinProb (range k) p N ≤ ∑ S ∈ F, w S * redWinProb S p N := by
  calc redWinProb (range k) p N = ∑ S ∈ F, w S * redWinProb (range k) p N := by
        rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun S hS =>
        mul_le_mul_of_nonneg_left (redWinProb_range_le hp (hF S hS)) (hw0 S hS)

/-! ### The best attack rate -/

-- The likelihood bound of a sample with `k` successes among `n`, from the Bernoulli MLE.
private theorem pow_mul_pow_le {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    y ^ k * (1 - y) ^ (n - k) ≤ ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  set x : Fin n → Bool := fun i => decide ((i : ℕ) < k) with hx
  have hcount : #(univ.filter fun i : Fin n => x i = true) = k := by
    have : (univ.filter fun i : Fin n => x i = true) =
        (univ.filter fun i : Fin n => (i : ℕ) < k) := by
      ext i; simp [hx]
    rw [this, Fin.card_filter_val_lt, min_eq_right hk]
  have h := bernoulliLikelihood_le x hn hy
  rw [bernoulliLikelihood_eq_pow, bernoulliLikelihood_eq_pow, sampleProportion, hcount] at h
  exact h

/-- **Red's best attack rate against the first tasks.** For $0 < k < N$ and $c = k/N$, the largest
winning probability of red over attack probabilities $p \in [0, 1]$ against the first $k$ tasks is
$(1 - c)\,c^{c/(1 - c)}$, attained at $p = 1 - c^{1/(N - k)}$. It depends only on $c$.

Source: derived here. -/
theorem isGreatest_redWinProb_range {k N : ℕ} (hk : 0 < k) (hkN : k < N) {c : ℝ}
    (hc : c = k / N) :
    IsGreatest ((fun p => redWinProb (range k) p N) '' Set.Icc 0 1)
      ((1 - c) * c ^ (c / (1 - c))) ∧
    redWinProb (range k) (1 - c ^ ((1 : ℝ) / (N - k))) N = (1 - c) * c ^ (c / (1 - c)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (hk.trans hkN)
  have hm : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := by exact_mod_cast hkN
    linarith
  have hc0 : 0 < c := by rw [hc]; exact div_pos (by exact_mod_cast hk) hN
  have hc1 : c < 1 := by rw [hc, div_lt_one hN]; exact_mod_cast hkN
  have hratio : c / (1 - c) = k / ((N : ℝ) - k) := by
    rw [hc]; field_simp
  set m := N - k with hmdef
  have hmcast : ((m : ℕ) : ℝ) = (N : ℝ) - k := by rw [hmdef]; push_cast [hkN.le]; ring
  have hm0 : m ≠ 0 := by omega
  set M := (1 - c) * c ^ (c / (1 - c)) with hM
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (Real.rpow_nonneg hc0.le _)
  -- the power `m` of the bound
  have hMpow : M ^ m = c ^ k * (1 - c) ^ m := by
    rw [hM, mul_pow, ← Real.rpow_natCast (c ^ (c / (1 - c))), ← Real.rpow_mul hc0.le, hratio,
      hmcast, div_mul_cancel₀ _ hm.ne', Real.rpow_natCast]
    ring
  have hatt : redWinProb (range k) (1 - c ^ ((1 : ℝ) / (N - k))) N = M := by
    rw [redWinProb_range hkN.le, sub_sub_cancel]
    have hN' : (N : ℝ) / ((N : ℝ) - k) = 1 + k / ((N : ℝ) - k) := by
      field_simp; ring
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le,
      ← Real.rpow_mul hc0.le, one_div_mul_eq_div, one_div_mul_eq_div, hN',
      Real.rpow_add hc0, Real.rpow_one, hM, hratio]
    ring
  refine ⟨⟨⟨1 - c ^ ((1 : ℝ) / (N - k)), ?_, hatt⟩, ?_⟩, hatt⟩
  · -- the attaining rate lies in `[0, 1]`
    have : c ^ ((1 : ℝ) / (N - k)) ≤ 1 := Real.rpow_le_one hc0.le hc1.le (by positivity)
    exact ⟨by linarith, by linarith [Real.rpow_nonneg hc0.le ((1 : ℝ) / (N - k))]⟩
  · rintro _ ⟨p, hp, rfl⟩
    simp only
    rw [redWinProb_range hkN.le]
    set q := 1 - p with hq
    have hq0 : 0 ≤ q := by linarith [hp.2]
    have hq1 : q ≤ 1 := by linarith [hp.1]
    have hy : q ^ m ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hq0 m, pow_le_one₀ hq0 hq1⟩
    have hf0 : 0 ≤ q ^ k - q ^ N := by
      rw [sub_nonneg]; exact pow_le_pow_of_le_one hq0 hq1 hkN.le
    have hfpow : (q ^ k - q ^ N) ^ m = (q ^ m) ^ k * (1 - q ^ m) ^ m := by
      have hN' : N = k + m := by omega
      rw [hN', pow_add, ← mul_one_sub, mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
    have hb := pow_mul_pow_le (hk.trans hkN) hkN.le hy
    rw [← hmdef, ← hc] at hb
    rw [← pow_le_pow_iff_left₀ hf0 hM0 hm0, hfpow, hMpow]
    exact hb

/-! ### A uniformly random audit set -/

-- The sets of size `k` that do not contain the task `t`.
private theorem filter_powersetCard_notMem {k N t : ℕ} :
    ((range N).powersetCard k).filter (fun S => t ∉ S) = ((range N).erase t).powersetCard k := by
  ext S
  simp only [mem_filter, mem_powersetCard, subset_erase]
  tauto

/-- **A uniformly random audit set.** For $0 < N$, $k \le N$ and every $p$, the mean of red's
winning probability over all audit sets of $k$ of the $N$ tasks is $(1 - k/N)(1 - (1 - p)^N)$.

Source: derived here. -/
theorem sum_powersetCard_redWinProb {k N : ℕ} (hN : 0 < N) (hk : k ≤ N) (p : ℝ) :
    (∑ S ∈ (range N).powersetCard k, redWinProb S p N) / N.choose k =
      (1 - (k : ℝ) / N) * (1 - (1 - p) ^ N) := by
  have htot : ∑ t ∈ range N, p * (1 - p) ^ t = 1 - (1 - p) ^ N := by
    have := redWinProb_range (Nat.zero_le N) p
    rw [redWinProb_eq] at this
    simpa using this
  have hswap : ∑ S ∈ (range N).powersetCard k, redWinProb S p N =
      ∑ t ∈ range N, ((N - 1).choose k : ℝ) * (p * (1 - p) ^ t) := by
    simp only [redWinProb_eq]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter_add_sum_filter_not _ (fun S => t ∉ S)]
    rw [sum_congr rfl (fun S hS => ite_eq_right (mem_filter.1 hS).2),
      sum_congr rfl (fun S hS => ite_eq_left (not_not.1 (mem_filter.1 hS).2)), sum_const_zero,
      add_zero, sum_const, nsmul_eq_mul, filter_powersetCard_notMem, card_powersetCard,
      card_erase_of_mem ht, card_range]
  have hchoose : ((N - 1).choose k : ℝ) * N = N.choose k * (N - k) := by
    have h := Nat.choose_mul_succ_eq (N - 1) k
    rw [Nat.sub_add_cancel hN] at h
    have h' : ((N - 1).choose k : ℝ) * N = N.choose k * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast h
    rwa [Nat.cast_sub hk] at h'
  have hpos : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hswap, ← mul_sum, htot]
  field_simp
  linear_combination (1 - (1 - p) ^ N) * hchoose

/-- **Against a random audit set red attacks every task.** For $0 < k < N$ and $c = k/N$, the
largest value of $(1 - c)(1 - (1 - p)^N)$ over $p \in [0, 1]$ is $1 - c$, attained at $p = 1$, and
it is strictly more than red's best winning probability $(1 - c)\,c^{c/(1 - c)}$ against the
first $k$ tasks.

Source: derived here. -/
theorem isGreatest_random_and_lt {k N : ℕ} (hk : 0 < k) (hkN : k < N) {c : ℝ}
    (hc : c = k / N) :
    IsGreatest ((fun p : ℝ => (1 - c) * (1 - (1 - p) ^ N)) '' Set.Icc 0 1) (1 - c) ∧
      (1 - c) * c ^ (c / (1 - c)) < 1 - c := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (hk.trans hkN)
  have hc0 : 0 < c := by rw [hc]; exact div_pos (by exact_mod_cast hk) hN
  have hc1 : c < 1 := by rw [hc, div_lt_one hN]; exact_mod_cast hkN
  refine ⟨⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [zero_pow (by omega : N ≠ 0)]
  · rintro _ ⟨p, hp, rfl⟩
    have : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith [hp.2]) N
    simp only
    nlinarith
  · have : c ^ (c / (1 - c)) < 1 :=
      Real.rpow_lt_one hc0.le hc1 (div_pos hc0 (by linarith))
    nlinarith

end Cslib.MachineLearning.UpfrontAuditing
