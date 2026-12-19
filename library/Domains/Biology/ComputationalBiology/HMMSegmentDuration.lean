/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segment duration laws in hidden Markov models

The hidden states of a hidden Markov model with transition weights `a` move along a path
`z 0, z 1, …`, and a path that enters a set `A` of states (a segment type, such as a membrane
helix) at position `0` spends a number `D` of consecutive positions in `A` before leaving it. Here
`sojournProb h A s d` sums the transition weights `a(z 0, z 1) ⋯ a(z (d - 1), z d)` of the state
paths that start at `s`, lie in `A` at the positions `0, …, d - 1` and leave `A` at position `d`,
and `entryDurationProb h A e d` weights these sums by the transition weights from a state `e`
into `A`. Reynolds et al. (2008) compare the following constructions of `D`:

* a single state `s` whose transition weights sum to `1`, with self-transition weight `1 - p`,
  gives the geometric law `p (1 - p) ^ (d - 1)` (`sojournProb_singleton`), with mode `1`, mean
  `1 / p` and positive mass at every `d ≥ 1` for `0 < p < 1`
  (`MathlibExt.Probability.Distributions.NegativeBinomialTrials`);
* a ladder of `D` non-self-looping states entered with skip weights `w` gives exactly the law
  `w` on `{1, …, D}` (`ladder`, `entryDurationProb_ladder`);
* a chain of `r ≥ 1` self-looping states with common exit weight `p` gives the negative binomial
  law `C(d - 1, r - 1) p ^ r (1 - p) ^ (d - r)` on `{r, r + 1, …}` (`selfLoopChain`,
  `entryDurationProb_selfLoopChain`), which for `0 < p < 1` is no law with bounded support
  (`entryDurationProb_selfLoopChain_ne`);
* an explicit duration counter, sampled on entry from a law `q` and decremented at each position,
  holds the state for exactly the sampled number of positions (`explicitDurationProb_eq`), so it
  realizes a fixed duration, any law on a window `{D_min, …, D_max}`, and the geometric law.

`segmentDuration_constructions` collects the comparison: the ladder and the explicit counter
realize every law on `{1, …, D}` exactly, and the chain realizes negative binomial laws only.

The hidden Markov model is `Cslib.MachineLearning.Sequence.HiddenMarkov.HMM`; observations and
emission weights play no role in the durations.

## References

* S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and
  signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008),
  e1000213, Background, "Duration modeling".
-/

@[expose] public section

open Finset ProbabilityTheory Cslib.MachineLearning.Sequence.HiddenMarkov

namespace Domains.Biology.ComputationalBiology.HMMSegmentDuration

variable {S O : Type*} [Fintype S] [DecidableEq S]

/-- **Stochastic transition weights.** The transition weights `a` of an HMM `h` with finite state
set `S` and real weights are stochastic when `0 ≤ a(s, t)` for all states `s, t` and
`∑_t a(s, t) = 1` for every state `s`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Hidden Markov Models", Eq. (1). -/
def IsStochastic (h : HMM S O ℝ) : Prop :=
  (∀ s t, 0 ≤ h.trans s t) ∧ ∀ s, ∑ t, h.trans s t = 1

/-- **Sojourn weight of a segment.** For an HMM `h` with finite state set `S` and real transition
weights `a`, a finite set `A` of states, a state `s` and `d : ℕ`, `sojournProb h A s d` is the
sum of `a(z 0, z 1) a(z 1, z 2) ⋯ a(z (d - 1), z d)` over the state paths
`z = (z 0, …, z d) ∈ S ^ (d + 1)` with `z 0 = s`, `z i ∈ A` for `i < d` and `z d ∉ A`. At `d = 0`
the empty product is `1`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
noncomputable def sojournProb (h : HMM S O ℝ) (A : Finset S) (s : S) (d : ℕ) : ℝ :=
  ∑ z : Fin (d + 1) → S,
    if z 0 = s ∧ ∀ i : Fin (d + 1), (z i ∈ A ↔ (i : ℕ) < d) then
      ∏ i : Fin d, h.trans (z i.castSucc) (z i.succ)
    else 0

/-- **Duration weight after an entry transition.** For an HMM `h` with finite state set `S` and
real transition weights `a`, a finite set `A` of states, a state `e` and `d : ℕ`,
`entryDurationProb h A e d = ∑_{s ∈ A} a(e, s) · sojournProb h A s d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
noncomputable def entryDurationProb (h : HMM S O ℝ) (A : Finset S) (e : S) (d : ℕ) : ℝ :=
  ∑ s ∈ A, h.trans e s * sojournProb h A s d

/-- **Paths of length zero.** For an HMM `h` with finite state set `S` and real transition
weights, a finite set `A` of states and a state `s`, `sojournProb h A s 0` is `0` if `s ∈ A` and
`1` if `s ∉ A`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem sojournProb_zero (h : HMM S O ℝ) (A : Finset S) (s : S) :
    sojournProb h A s 0 = if s ∈ A then 0 else 1 := by
  unfold sojournProb
  rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, sum_eq_single s]
  · by_cases hs : s ∈ A <;> simp [hs]
  · intro b _ hb
    simp [hb]
  · simp

omit [Fintype S] [DecidableEq S] in
private theorem prod_cons (h : HMM S O ℝ) (a : S) {d : ℕ} (y : Fin (d + 1) → S) :
    ∏ i : Fin (d + 1), h.trans ((Fin.cons a y : Fin (d + 2) → S) i.castSucc)
        ((Fin.cons a y : Fin (d + 2) → S) i.succ) =
      h.trans a (y 0) * ∏ i : Fin d, h.trans (y i.castSucc) (y i.succ) := by
  rw [Fin.prod_univ_succ]
  congr 1

/-- **First-step decomposition.** For an HMM `h` with finite state set `S` and real transition
weights `a`, a finite set `A` of states, a state `s` and `d : ℕ`,
`sojournProb h A s (d + 1) = ∑_t a(s, t) · sojournProb h A t d` if `s ∈ A`, and
`sojournProb h A s (d + 1) = 0` if `s ∉ A`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem sojournProb_succ (h : HMM S O ℝ) (A : Finset S) (s : S) (d : ℕ) :
    sojournProb h A s (d + 1) = if s ∈ A then ∑ t, h.trans s t * sojournProb h A t d else 0 := by
  have hcons : ∀ (a : S) (y : Fin (d + 1) → S),
      (if (Fin.cons a y : Fin (d + 1 + 1) → S) 0 = s ∧ ∀ i : Fin (d + 1 + 1),
          ((Fin.cons a y : Fin (d + 1 + 1) → S) i ∈ A ↔ (i : ℕ) < d + 1) then
        ∏ i : Fin (d + 1), h.trans ((Fin.cons a y : Fin (d + 1 + 1) → S) i.castSucc)
          ((Fin.cons a y : Fin (d + 1 + 1) → S) i.succ) else 0) =
      if a = s ∧ a ∈ A ∧ ∀ j : Fin (d + 1), (y j ∈ A ↔ (j : ℕ) < d) then
        h.trans a (y 0) * ∏ j : Fin d, h.trans (y j.castSucc) (y j.succ) else 0 := by
    intro a y
    have hc : ((Fin.cons a y : Fin (d + 1 + 1) → S) 0 = s ∧ ∀ i : Fin (d + 1 + 1),
          ((Fin.cons a y : Fin (d + 1 + 1) → S) i ∈ A ↔ (i : ℕ) < d + 1)) ↔
        (a = s ∧ a ∈ A ∧ ∀ j : Fin (d + 1), (y j ∈ A ↔ (j : ℕ) < d)) := by
      simp [Fin.forall_fin_succ]
    by_cases hcond : a = s ∧ a ∈ A ∧ ∀ j : Fin (d + 1), (y j ∈ A ↔ (j : ℕ) < d)
    · rw [ite_eq_left (hc.2 hcond), ite_eq_left hcond, prod_cons]
    · rw [ite_eq_right (fun h' => hcond (hc.1 h')), ite_eq_right hcond]
  have hL : sojournProb h A s (d + 1) = ∑ a, ∑ y : Fin (d + 1) → S,
      if a = s ∧ a ∈ A ∧ ∀ j : Fin (d + 1), (y j ∈ A ↔ (j : ℕ) < d) then
        h.trans a (y 0) * ∏ j : Fin d, h.trans (y j.castSucc) (y j.succ) else 0 := by
    unfold sojournProb
    rw [← (Fin.consEquiv fun _ : Fin (d + 1 + 1) => S).sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => hcons a y
  rw [hL, sum_eq_single s (fun a _ ha => sum_eq_zero fun y _ =>
    ite_eq_right (fun h' => ha h'.1)) (by simp)]
  by_cases hs : s ∈ A
  · rw [ite_eq_left hs]
    unfold sojournProb
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (y 0)]
    · by_cases hC : ∀ j : Fin (d + 1), (y j ∈ A ↔ (j : ℕ) < d)
      · rw [ite_eq_left (by simp [hs, hC]), ite_eq_left (by simp [hC])]
      · rw [ite_eq_right (fun h' => hC h'.2.2), ite_eq_right (fun h' => hC h'.2), mul_zero]
    · intro t _ ht
      rw [ite_eq_right (fun h' => ht h'.1.symm), mul_zero]
    · simp
  · rw [ite_eq_right hs]
    exact sum_eq_zero fun y _ => ite_eq_right (fun h' => hs h'.2.1)

/-- Outside `A`, the only path leaves at once. -/
private theorem sojournProb_of_notMem (h : HMM S O ℝ) {A : Finset S} {s : S} (hs : s ∉ A)
    (d : ℕ) : sojournProb h A s d = if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp [sojournProb_zero, hs]
  | succ d => simp [sojournProb_succ, hs]

/-- **A single state produces geometric segments.** Let `h` be an HMM with finite state set `S`
and real transition weights `a`, let `p : ℝ`, and let `s` be a state whose transition weights sum
to `1`, `∑_t a(s, t) = 1`, with self-transition weight `a(s, s) = 1 - p`. Then for every `d : ℕ`,
`sojournProb h {s} s d = geometricTrialsPMF p d`, which is `p (1 - p) ^ (d - 1)` for `d ≥ 1` and
`0` for `d = 0`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem sojournProb_singleton (h : HMM S O ℝ) {s : S} {p : ℝ} (hrow : ∑ t, h.trans s t = 1)
    (hss : h.trans s s = 1 - p) (d : ℕ) : sojournProb h {s} s d = geometricTrialsPMF p d := by
  induction d with
  | zero => simp [sojournProb_zero, geometricTrialsPMF]
  | succ d ih =>
    rw [sojournProb_succ, ite_eq_left (mem_singleton_self s),
      ← add_sum_erase _ _ (mem_univ s), ih, hss]
    have hout : ∀ t ∈ univ.erase s,
        h.trans s t * sojournProb h {s} t d = h.trans s t * (if d = 0 then 1 else 0) := by
      intro t ht
      rw [sojournProb_of_notMem h (by simpa using (mem_erase.1 ht).1)]
    have hsum : ∑ t ∈ univ.erase s, h.trans s t = p := by
      have := add_sum_erase univ (h.trans s) (mem_univ s)
      rw [hrow, hss] at this
      linarith
    rw [sum_congr rfl hout, ← sum_mul, hsum, geometricTrialsPMF_succ]
    split_ifs <;> ring

/-- **Ladder of non-self-looping states.** For `D : ℕ` and weights `w : ℕ → ℝ`, `ladder D w` is
the HMM with states `Option (Fin D)`, one observation, initial weight `1` at `none` and `0`
elsewhere, emission weights `1`, and transition weights `a(none, some k) = w (k + 1)`,
`a(none, none) = 1 - ∑_{k < D} w (k + 1)`, `a(some 0, none) = 1`,
`a(some (k + 1), some k) = 1`, and `0` for every other pair. Naming convention: `none` is the
entry point, and `some k` is the ladder state `k` steps before `some 0`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
noncomputable def ladder (D : ℕ) (w : ℕ → ℝ) : HMM (Option (Fin D)) Unit ℝ where
  init s := if s = none then 1 else 0
  trans
    | none, none => 1 - ∑ k : Fin D, w (k + 1)
    | none, some k => w (k + 1)
    | some k, none => if (k : ℕ) = 0 then 1 else 0
    | some k, some j => if (k : ℕ) = j + 1 then 1 else 0
  emit _ _ := 1

/-- A ladder state `some k` is held for exactly `k + 1` positions. -/
private theorem sojournProb_ladder (D : ℕ) (w : ℕ → ℝ) (k : Fin D) (d : ℕ) :
    sojournProb (ladder D w) (univ.erase none) (some k) d = if d = (k : ℕ) + 1 then 1 else 0 := by
  induction d generalizing k with
  | zero => simp [sojournProb_zero]
  | succ d ih =>
    rw [sojournProb_succ, ite_eq_left (by simp), Fintype.sum_option,
      sojournProb_of_notMem _ (by simp)]
    simp only [ih]
    by_cases hk : (k : ℕ) = 0
    · simp [ladder, hk]
    · obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
      have hmD : m < D := by have := k.2; omega
      rw [sum_eq_single ⟨m, hmD⟩]
      · simp [ladder, hm]
      · intro j _ hj
        have : m ≠ (j : ℕ) := fun h' => hj (Fin.ext h'.symm)
        simp [ladder, hm, this]
      · simp

/-- The ladder and chain states other than `none`. -/
private theorem sum_erase_none {n : ℕ} (f : Option (Fin n) → ℝ) :
    ∑ s ∈ (univ.erase none : Finset (Option (Fin n))), f s = ∑ k : Fin n, f (some k) := by
  have h1 := add_sum_erase univ f (mem_univ none)
  rw [Fintype.sum_option] at h1
  linarith

/-- **The ladder realizes its skip weights.** For `D : ℕ`, weights `w : ℕ → ℝ` and `d : ℕ`, the
duration weight of the ladder states entered from `none` is
`entryDurationProb (ladder D w) (univ.erase none) none d = w d` if `1 ≤ d ≤ D`, and `0`
otherwise.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem entryDurationProb_ladder (D : ℕ) (w : ℕ → ℝ) (d : ℕ) :
    entryDurationProb (ladder D w) (univ.erase none) none d =
      if 1 ≤ d ∧ d ≤ D then w d else 0 := by
  unfold entryDurationProb
  rw [sum_erase_none]
  simp only [sojournProb_ladder, mul_ite, mul_one, mul_zero]
  by_cases hd : 1 ≤ d ∧ d ≤ D
  · rw [ite_eq_left hd, sum_eq_single ⟨d - 1, by omega⟩]
    · simp [ladder, show d - 1 + 1 = d by omega]
    · intro j _ hj
      have : d ≠ (j : ℕ) + 1 := fun h' => hj (Fin.ext (by simp; omega))
      simp [this]
    · simp
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun j _ => ?_
    have : d ≠ (j : ℕ) + 1 := fun h' => hd ⟨by omega, by have := j.2; omega⟩
    simp [this]

/-- **Stochastic ladder transitions.** For `D : ℕ` and weights `w : ℕ → ℝ` with `0 ≤ w d` for
every `d` and `∑_{k < D} w (k + 1) ≤ 1`, the transition weights of `ladder D w` are stochastic.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem ladder_isStochastic {D : ℕ} {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d)
    (hsum : ∑ k : Fin D, w (k + 1) ≤ 1) : IsStochastic (ladder D w) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | k) (_ | j) <;> simp only [ladder] <;> try split_ifs
    all_goals first | linarith | exact hw _
  · rintro (_ | k)
    · simp [Fintype.sum_option, ladder]
    · rw [Fintype.sum_option]
      by_cases hk : (k : ℕ) = 0
      · simp [ladder, hk]
      · obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
        have hmD : m < D := by have := k.2; omega
        rw [sum_eq_single ⟨m, hmD⟩]
        · simp [ladder, hm]
        · intro j _ hj
          have : m ≠ (j : ℕ) := fun h' => hj (Fin.ext h'.symm)
          simp [ladder, hm, this]
        · simp

/-- **Chain of self-looping states.** For `r : ℕ` and `p : ℝ`, `selfLoopChain r p` is the HMM
with states `Option (Fin r)`, one observation, initial weight `1` at `none` and `0` elsewhere,
emission weights `1`, and transition weights `a(some k, some k) = 1 - p`,
`a(some (k + 1), some k) = p`, `a(some 0, none) = p`, `a(none, some k) = 1` if `k + 1 = r`,
`a(none, none) = 1` if `r = 0`, and `0` for every other pair. Naming convention: `none` is the
entry point, and `some k` is the chain state `k` steps before `some 0`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
noncomputable def selfLoopChain (r : ℕ) (p : ℝ) : HMM (Option (Fin r)) Unit ℝ where
  init s := if s = none then 1 else 0
  trans
    | none, none => if r = 0 then 1 else 0
    | none, some k => if (k : ℕ) + 1 = r then 1 else 0
    | some k, none => if (k : ℕ) = 0 then p else 0
    | some k, some j => if k = j then 1 - p else if (k : ℕ) = j + 1 then p else 0
  emit _ _ := 1

/-- A chain state `some k` is followed by `k + 1` geometric sojourns. -/
private theorem sojournProb_selfLoopChain (r : ℕ) (p : ℝ) (k : Fin r) (d : ℕ) :
    sojournProb (selfLoopChain r p) (univ.erase none) (some k) d =
      negBinomialTrialsPMF ((k : ℕ) + 1) p d := by
  induction d generalizing k with
  | zero => simp [sojournProb_zero, negBinomialTrialsPMF_of_lt p (Nat.succ_pos (k : ℕ))]
  | succ d ih =>
    rw [sojournProb_succ, ite_eq_left (by simp), Fintype.sum_option,
      sojournProb_of_notMem _ (by simp)]
    simp only [ih]
    by_cases hk : (k : ℕ) = 0
    · rw [sum_eq_single k]
      · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
        simp only [selfLoopChain, hk, ↓reduceIte, Nat.zero_add, negBinomialTrialsPMF_one,
          geometricTrialsPMF_succ]
        split_ifs <;> ring
      · intro j _ hj
        have h1 : k ≠ j := fun h' => hj h'.symm
        have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
        simp [selfLoopChain, h1, h2]
      · simp
    · obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
      have hmr : m < r := by have := k.2; omega
      rw [← add_sum_erase _ _ (mem_univ k), sum_eq_single_of_mem (⟨m, hmr⟩ : Fin r)
        (by simp [Fin.ext_iff, hm])]
      · have hne : k ≠ ⟨m, hmr⟩ := by simp [Fin.ext_iff, hm]
        have hne' : (⟨m, hmr⟩ : Fin r) ≠ k := fun h' => hne h'.symm
        simp only [selfLoopChain, hm, ↓reduceIte, hne, Nat.add_one_ne_zero, zero_mul]
        rw [negBinomialTrialsPMF_succ_succ (by omega)]
        ring
      · intro j hj hjm
        have h1 : k ≠ j := fun h' => (mem_erase.1 hj).1 h'.symm
        have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h' => hjm (Fin.ext (by simp; omega))
        simp [selfLoopChain, h1, h2]

/-- **A chain of self-looping states produces negative binomial segments.** For `r ≥ 1`,
`p : ℝ` and `d : ℕ`, the duration weight of the chain states entered from `none` is
`entryDurationProb (selfLoopChain r p) (univ.erase none) none d = negBinomialTrialsPMF r p d`,
which is `C(d - 1, r - 1) p ^ r (1 - p) ^ (d - r)` for `d ≥ r` and `0` for `d < r`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem entryDurationProb_selfLoopChain {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (d : ℕ) :
    entryDurationProb (selfLoopChain r p) (univ.erase none) none d =
      negBinomialTrialsPMF r p d := by
  unfold entryDurationProb
  rw [sum_erase_none]
  simp only [sojournProb_selfLoopChain]
  rw [sum_eq_single ⟨r - 1, by omega⟩]
  · simp [selfLoopChain, show r - 1 + 1 = r by omega]
  · intro j _ hj
    have : (j : ℕ) + 1 ≠ r := fun h' => hj (Fin.ext (by simp; omega))
    simp [selfLoopChain, this]
  · simp

/-- **Chain durations have unbounded support.** For `r ≥ 1` and `0 < p < 1`, and for any weights
`w : ℕ → ℝ` and `D : ℕ` with `w d = 0` for every `d > D`, the duration weights
`entryDurationProb (selfLoopChain r p) (univ.erase none) none` differ from `w`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem entryDurationProb_selfLoopChain_ne {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) {w : ℕ → ℝ} {D : ℕ} (hw : ∀ d, D < d → w d = 0) :
    entryDurationProb (selfLoopChain r p) (univ.erase none) none ≠ w := by
  intro heq
  have h1 := congrFun heq (D + r)
  rw [entryDurationProb_selfLoopChain hr, hw _ (by omega)] at h1
  exact (negBinomialTrialsPMF_pos (by omega) hp hp1).ne' h1

/-- **Stochastic chain transitions.** For `r : ℕ` and `0 ≤ p ≤ 1`, the transition weights of
`selfLoopChain r p` are stochastic.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem selfLoopChain_isStochastic {r : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStochastic (selfLoopChain r p) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | k) (_ | j) <;> simp only [selfLoopChain] <;> split_ifs <;> linarith
  · rintro (_ | k)
    · rw [Fintype.sum_option]
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr
        simp [selfLoopChain]
      · rw [sum_eq_single ⟨r - 1, by omega⟩]
        · simp [selfLoopChain, show r - 1 + 1 = r by omega, hr.ne']
        · intro j _ hj
          have : (j : ℕ) + 1 ≠ r := fun h' => hj (Fin.ext (by simp; omega))
          simp [selfLoopChain, this]
        · simp
    · rw [Fintype.sum_option, ← add_sum_erase _ _ (mem_univ k)]
      by_cases hk : (k : ℕ) = 0
      · have hz : ∀ j ∈ univ.erase k, (selfLoopChain r p).trans (some k) (some j) = 0 := by
          intro j hj
          have h1 : k ≠ j := fun h' => (mem_erase.1 hj).1 h'.symm
          have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
          simp [selfLoopChain, h1, h2]
        rw [sum_eq_zero hz]
        simp [selfLoopChain, hk]
      · obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
        have hmr : m < r := by have := k.2; omega
        rw [sum_eq_single_of_mem (⟨m, hmr⟩ : Fin r) (by simp [Fin.ext_iff, hm])]
        · have hne : k ≠ ⟨m, hmr⟩ := by simp [Fin.ext_iff, hm]
          simp [selfLoopChain, hm, hne]
        · intro j hj hjm
          have h1 : k ≠ j := fun h' => (mem_erase.1 hj).1 h'.symm
          have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h' => hjm (Fin.ext (by simp; omega))
          simp [selfLoopChain, h1, h2]

/-- **Explicit duration counter.** For weights `q : ℕ → ℝ` on counter values and `d : ℕ`,
`explicitDurationProb q d` is the sum of `q c` over the counter values `c : ℕ` with `0 < c - t`
for every `t < d` and `c - d = 0`, in natural-number subtraction: a counter sampled as `c` on
entry and decremented at each position has the value `c - t` at position `t`, and the state is
held at the positions where it is positive.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
noncomputable def explicitDurationProb (q : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑' c : ℕ, if (∀ t < d, 0 < c - t) ∧ c - d = 0 then q c else 0

/-- **The explicit counter realizes its duration law.** For weights `q : ℕ → ℝ` and `d : ℕ`,
`explicitDurationProb q d = q d`. In particular a fixed duration (`q` the indicator of one
value), any law on a window `{D_min, …, D_max}`, and the geometric law `geometricTrialsPMF p` are
realized exactly.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem explicitDurationProb_eq (q : ℕ → ℝ) (d : ℕ) : explicitDurationProb q d = q d := by
  have hc : ∀ c : ℕ, ((∀ t < d, 0 < c - t) ∧ c - d = 0) ↔ c = d := by
    intro c
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos d with hd | hd
      · omega
      · have := h1 (d - 1) (by omega)
        omega
    · rintro rfl
      exact ⟨fun t ht => by omega, Nat.sub_self c⟩
  unfold explicitDurationProb
  simp only [hc]
  rw [tsum_eq_single d (fun c hcd => by simp [hcd])]
  simp

/-- **Ladders and explicit counters versus chains of self-looping states.** Let `D : ℕ` and let
`w : ℕ → ℝ` be a law on `{1, …, D}`: `0 ≤ w d` for every `d`, `w d = 0` unless `1 ≤ d ≤ D`, and
`∑_{k < D} w (k + 1) = 1`. Then the ladder `ladder D w` has stochastic transition weights and
its duration weights entered from `none` are `w`, and the explicit counter with law `w` has the
duration weights `w`. For `r ≥ 1` and `0 < p < 1`, the chain `selfLoopChain r p` has stochastic
transition weights, its duration weights entered from `none` are `negBinomialTrialsPMF r p`,
and they differ from every `w' : ℕ → ℝ` that vanishes beyond some `D' : ℕ`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem segmentDuration_constructions {D : ℕ} {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d)
    (hsupp : ∀ d, ¬(1 ≤ d ∧ d ≤ D) → w d = 0) (hsum : ∑ k : Fin D, w (k + 1) = 1)
    {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (IsStochastic (ladder D w) ∧ entryDurationProb (ladder D w) (univ.erase none) none = w) ∧
      explicitDurationProb w = w ∧
      (IsStochastic (selfLoopChain r p) ∧
        entryDurationProb (selfLoopChain r p) (univ.erase none) none = negBinomialTrialsPMF r p ∧
        ∀ (w' : ℕ → ℝ) (D' : ℕ), (∀ d, D' < d → w' d = 0) →
          entryDurationProb (selfLoopChain r p) (univ.erase none) none ≠ w') := by
  refine ⟨⟨ladder_isStochastic hw hsum.le, funext fun d => ?_⟩,
    funext fun d => explicitDurationProb_eq w d,
    ⟨selfLoopChain_isStochastic hp.le hp1.le,
      funext fun d => entryDurationProb_selfLoopChain hr p d,
      fun w' D' hw' => entryDurationProb_selfLoopChain_ne hr hp hp1 hw'⟩⟩
  rw [entryDurationProb_ladder]
  by_cases hd : 1 ≤ d ∧ d ≤ D
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd, hsupp d hd]

end Domains.Biology.ComputationalBiology.HMMSegmentDuration
