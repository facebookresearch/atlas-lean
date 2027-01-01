/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLUCB.BoundedPolicy
public import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw
public import CSLibExt.MachineLearning.UCB.RegretBound
import CSLibExt.MachineLearning.Bandit.RewardStackRounds
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder

/-!
# Pull-count decomposition for kl-UCB with bounded rewards

How often does kl-UCB pull an arm $a$ in $T$ rounds? Each pull of $a$ after the first $K$ rounds
happens because the index of $a$ is the largest. Fix another arm $a^*$ and a level $q \in [0, 1]$.
Either the index of $a^*$ is at most $q$, or the index of $a$ exceeds $q$; in the second case the
mean $\hat\mu$ of the rewards of $a$ is at least $q$, or $N\, d(\hat\mu, q)$ is at most the
exploration budget, $N$ being the number of pulls of $a$ and $d$ the Bernoulli relative entropy.
The pulls of $a$ have distinct numbers of earlier pulls, so each of these events about the
first $n$ rewards of $a$ is counted at most once. With $a^*$ an optimal arm and $q$ its mean, this
splits the expected number of pulls of a suboptimal arm into the terms that the analysis of
kl-UCB bounds one by one (`lintegral_pullCount_boundedKLUCB_le`).

The argument runs in the reward-stack model of the bandit, whose history has the law of the
rounds for every policy, and holds for every policy that follows kl-UCB, with any choice among
tied arms, random or not.

## References

* O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
  confidence bounds for optimal sequential allocation*, Annals of Statistics 41 (2013).
-/

public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory
open scoped ENNReal unitInterval

namespace Cslib.MachineLearning.KLUCB

variable {k : ℕ}

/-! ### The index read off the stacks -/

section Stacks

variable {T : ℕ} {h : History k T} {x : ℕ → Fin k → ℝ}

-- If every reward of `h` is the next unused entry of its arm's stack in `x`, the `m`-th reward
-- of arm `c` read off the first `t` rounds is the entry `x m c` when `c` has more than `m` pulls.
private theorem nthReward_take
    (hR : ∀ u : Fin T, (h u).2 = x (pullCount (h u).1 (Fin.take u u.isLt.le h)) (h u).1)
    (c : Fin k) (m : ℕ) : ∀ (t : ℕ) (ht : t ≤ T),
      nthReward c (Fin.take t ht h) m = if m < pullCount c (Fin.take t ht h) then x m c else 0
  | 0, _ => by simp [nthReward, pullCount]
  | t + 1, ht => by
    have ht' : t < T := by omega
    have ih := nthReward_take hR c m t ht'.le
    rw [Fin.take_succ_eq_snoc _ ht']
    rw [show h ⟨t, ht'⟩ = ((h ⟨t, ht'⟩).1, (h ⟨t, ht'⟩).2) from rfl, nthReward_snoc,
      pullCount_snoc, ih, hR ⟨t, ht'⟩]
    have hc : Fin.take (⟨t, ht'⟩ : Fin T) (⟨t, ht'⟩ : Fin T).isLt.le h = Fin.take t ht'.le h := rfl
    rw [hc]
    by_cases ha : (h ⟨t, ht'⟩).1 = c
    · subst ha
      split_ifs <;> first | omega | simp_all
    · simp only [ha, false_and, ↓reduceIte, add_zero]

-- Under the same hypothesis, the kl-UCB index of arm `c` after the first `t` rounds is computed
-- from the first `N` entries of its stack, `N` being its number of pulls.
private theorem boundedKLIndex_take
    (hR : ∀ u : Fin T, (h u).2 = x (pullCount (h u).1 (Fin.take u u.isLt.le h)) (h u).1)
    (f : ℕ → ℝ) (t : ℕ) (ht : t ≤ T) (c : Fin k) :
    boundedKLIndex f (Fin.take t ht h) c =
      klIndex (Set.projIcc 0 1 zero_le_one
        (UCB.empMean (fun s ↦ x s c) (pullCount c (Fin.take t ht h))))
        (pullCount c (Fin.take t ht h)) (f t) := by
  rw [boundedKLIndex, histMean, UCB.empMean]
  congr 3
  exact sum_congr rfl fun m hm ↦ by rw [nthReward_take hR c m t ht]; simp [mem_range.1 hm]

end Stacks

/-! ### The count on one run -/

-- The event that the mean `μ̂` of the first `n` entries of arm `a`'s stack is at least `q`, or
-- satisfies `n d(μ̂, q) ≤ b`, with `μ̂` clipped to `[0, 1]` inside `d`.
private def Far (a : Fin k) (q : I) (b : ℝ) (n : ℕ) (x : ℕ → Fin k → ℝ) : Prop :=
  (q : ℝ) ≤ UCB.empMean (fun s ↦ x s a) n ∨
    (n : ℝ≥0∞) * binaryRelativeEntropy
      (Set.projIcc 0 1 zero_le_one (UCB.empMean (fun s ↦ x s a) n)) q ≤ ENNReal.ofReal b

-- If every arm is pulled once in the first `k` rounds, a round before round `k` pulls an arm
-- not pulled before.
private theorem pullCount_take_eq_zero {T : ℕ} (hT : k ≤ T) {h : History k T}
    (hI : ∀ c, pullCount c (Fin.take k hT h) = 1) (u : Fin T) (hu : (u : ℕ) < k) :
    pullCount (h u).1 (Fin.take u u.isLt.le h) = 0 := by
  have h1 := hI (h u).1
  rw [pullCount_take] at h1
  rw [pullCount_take]
  have hlt : #{s : Fin T | (s : ℕ) < u ∧ (h s).1 = (h u).1} <
      #{s : Fin T | (s : ℕ) < k ∧ (h s).1 = (h u).1} := by
    refine card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact ⟨hs.1.trans hu, hs.2⟩
    · have := hsub (show u ∈ _ by simp [hu])
      simp at this
  omega

open Classical in
-- On a run where every reward is read off the stacks, every arm is pulled once in the first `k`
-- rounds and every later pull has the largest index, the pulls of `a` are at most
-- `1 + m`, plus the rounds `t ≥ k` where the index of `a*` is at most `q`, plus the counts
-- `n ∈ (m, T]` at which the stack of `a` is in the event `Far`.
private theorem pullCount_le_of_run {f : ℕ → ℝ} (hf : Monotone f) {T : ℕ}
    (hT : k ≤ T) {h : History k T} {x : ℕ → Fin k → ℝ}
    (hR : ∀ u : Fin T, (h u).2 = x (pullCount (h u).1 (Fin.take u u.isLt.le h)) (h u).1)
    (hI : ∀ c, pullCount c (Fin.take k hT h) = 1)
    (hM : ∀ u : Fin T, k ≤ (u : ℕ) → ∀ j, boundedKLIndex f (Fin.take u u.isLt.le h) j ≤
      boundedKLIndex f (Fin.take u u.isLt.le h) (h u).1)
    (a astar : Fin k) (q : I) (m : ℕ) :
    pullCount a h ≤ (m + 1) +
      #{u : Fin T | k ≤ (u : ℕ) ∧ boundedKLIndex f (Fin.take u u.isLt.le h) astar ≤ q} +
        #{n ∈ Ico (m + 1) (T + 1) | Far a q (f T) n x} := by
  classical
  set cnt : Fin T → ℕ := fun u ↦ pullCount a (Fin.take u u.isLt.le h) with hcnt
  set A := univ.filter fun u : Fin T ↦ (h u).1 = a ∧ cnt u < m + 1
  set B := univ.filter fun u : Fin T ↦
    k ≤ (u : ℕ) ∧ boundedKLIndex f (Fin.take u u.isLt.le h) astar ≤ q
  set C := univ.filter fun u : Fin T ↦ (h u).1 = a ∧ m + 1 ≤ cnt u ∧ Far a q (f T) (cnt u) x
  have hA : #A ≤ m + 1 := card_filter_pullCount_take_lt_le h a (m + 1)
  have hC : #C ≤ #{n ∈ Ico (m + 1) (T + 1) | Far a q (f T) n x} := by
    refine card_le_card_of_injOn cnt (fun u hu ↦ ?_) (fun u hu v hv huv ↦ ?_)
    · simp only [C, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
      exact ⟨⟨hu.2.1, Nat.lt_succ_of_le ((pullCount_le a _).trans u.isLt.le)⟩, hu.2.2⟩
    · simp only [C, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu hv
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (pullCount_take_lt_pullCount_take h hu.1 hlt).ne huv
      · exact (pullCount_take_lt_pullCount_take h hv.1 hlt).ne huv.symm
  have hsub : univ.filter (fun u : Fin T ↦ (h u).1 = a) ⊆ A ∪ B ∪ C := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and]
    by_cases hsmall : cnt u < m + 1
    · exact Or.inl (Or.inl ⟨hu, hsmall⟩)
    have hlarge : m + 1 ≤ cnt u := by omega
    have hku : k ≤ (u : ℕ) := by
      by_contra hlt
      have := pullCount_take_eq_zero hT hI u (by omega)
      rw [hu] at this
      simp only [hcnt] at hlarge
      omega
    by_cases hB : boundedKLIndex f (Fin.take u u.isLt.le h) astar ≤ q
    · exact Or.inl (Or.inr ⟨hku, hB⟩)
    refine Or.inr ⟨hu, hlarge, ?_⟩
    -- The index of `a` exceeds `q`.
    have hidx : q ≤ boundedKLIndex f (Fin.take u u.isLt.le h) a := by
      have := hM u hku astar
      rw [hu] at this
      exact (lt_of_not_ge hB).le.trans this
    rw [boundedKLIndex_take hR f u u.isLt.le a] at hidx
    by_cases hq : (q : ℝ) ≤ UCB.empMean (fun s ↦ x s a) (cnt u)
    · exact Or.inl hq
    right
    have hpq : Set.projIcc (0 : ℝ) 1 zero_le_one (UCB.empMean (fun s ↦ x s a) (cnt u)) ≤ q := by
      rw [← Subtype.coe_le_coe, Set.coe_projIcc]
      exact max_le q.2.1 ((min_le_right _ _).trans (lt_of_not_ge hq).le)
    exact ((le_klIndex_iff hpq).1 hidx).trans
      (ENNReal.ofReal_le_ofReal (hf (show (u : ℕ) ≤ T from u.isLt.le)))
  calc pullCount a h = #(univ.filter fun u : Fin T ↦ (h u).1 = a) := rfl
    _ ≤ #(A ∪ B ∪ C) := card_le_card hsub
    _ ≤ #A + #B + #C := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ _ := by omega

/-! ### The expected number of pulls -/

-- The event `Far` is measurable in the stacks.
private theorem measurableSet_far (a : Fin k) (q : I) (b : ℝ) (n : ℕ) :
    MeasurableSet {x : ℕ → Fin k → ℝ | Far a q b n x} := by
  have hmean : Measurable fun x : ℕ → Fin k → ℝ ↦ UCB.empMean (fun s ↦ x s a) n :=
    (Finset.measurable_sum _ fun s _ ↦
      (measurable_pi_apply a).comp (measurable_pi_apply s)).div_const _
  have hd : Measurable fun x : ℕ → Fin k → ℝ ↦ binaryRelativeEntropy
      (Set.projIcc 0 1 zero_le_one (UCB.empMean (fun s ↦ x s a) n)) q :=
    lowerSemicontinuous_binaryRelativeEntropy.measurable.comp
      (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
        hmean).prodMk measurable_const)
  exact (measurableSet_le measurable_const hmean).union
    (measurableSet_le (measurable_const.mul hd) measurable_const)

/-- **For any arms $a$ and $a^*$, any $q \in [0, 1]$, a nondecreasing $f$ and every integer
$m \ge 0$, the expected number of pulls of $a$ by kl-UCB in $T \ge K$ rounds is at most
$1 + m + \sum_{t=K}^{T-1} \mathbb{P}\{U_{a^*}(t) \le q\}$ plus
$\sum_{n > m} \mathbb{P}\{\hat\mu_{a,n} \ge q \text{ or } n\, d([\hat\mu_{a,n}], q) \le f(T)\}$,
with $U$ the index, $\hat\mu_{a,n}$ the mean of the first $n$ rewards of $a$, $[y]$ the clipping to
$[0, 1]$ and $d$ the Bernoulli relative entropy.** Let $\nu$ be a stochastic bandit with $K$ arms,
whose rewards may be any real numbers,
let $f : \mathbb{N} \to \mathbb{R}$ be nondecreasing and let a policy follow kl-UCB with the
schedule $f$: it pulls each arm once in the first $K$ rounds and then, after each history of
$t \ge K$ rounds, an arm of largest index
$U_b(t) = \sup\{\mu \in [0, 1] : N_b(t)\, d(\hat\mu_b(t), \mu) \le \max(f(t), 0)\}$, where
$N_b(t)$ is the number of pulls of $b$, $\hat\mu_b(t)$ the mean of its rewards clipped to
$[0, 1]$ and $d$ the Bernoulli relative entropy; the choice among tied arms may be random. For
each arm $b$, let its successive rewards be read off an independent sequence with the arm's reward
law, and let $\hat\mu_{b,n}$ be the mean of the first $n$ entries of that sequence. For every
integer horizon $T \ge K$, every integer $m \ge 0$, all arms $a, a^*$ and every $q \in [0, 1]$,
the number $N_a(T)$ of pulls of $a$ in the first $T$ rounds satisfies

$$
\mathbb{E}[N_a(T)] \le 1 + m + \sum_{t=K}^{T-1} \mathbb{P}\{U_{a^*}(t) \le q\}
  + \sum_{n=m+1}^{\infty} \mathbb{P}\bigl\{\hat\mu_{a,n} \ge q \ \text{or}\
    n\, d([\hat\mu_{a,n}], q) \le f(T)\bigr\},
$$

where $[y]$ is $y$ clipped to $[0, 1]$, a negative $f(T)$ acts as $0$, and the sums may be
infinite. With rewards in $[0, 1]$ the clipping changes nothing; with $a^*$ an optimal arm, $q$
its mean and $a$ a suboptimal arm, this is the decomposition used in the analysis of kl-UCB.

Source: derived here; in substance, O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and
G. Stoltz, *Kullback–Leibler upper confidence bounds for optimal sequential allocation*, Annals of
Statistics 41 (2013). -/
theorem lintegral_pullCount_boundedKLUCB_le {f : ℕ → ℝ} (hf : Monotone f)
    {π : Policy k} (hπ : IsBoundedKLUCB f π) (ν : StochasticBandit k) (a astar : Fin k) (q : I)
    {T : ℕ} (hT : k ≤ T) (m : ℕ) :
    ∫⁻ h, (pullCount a h : ℝ≥0∞) ∂canonicalLaw ν π T ≤
      1 + m + ∑ t ∈ Ico k T, canonicalLaw ν π t {g | boundedKLIndex f g astar ≤ q} +
        ∑' j : ℕ, UCB.stackLaw ν {x | (q : ℝ) ≤ UCB.empMean (fun s ↦ x s a) (m + 1 + j) ∨
          ((m + 1 + j : ℕ) : ℝ≥0∞) * binaryRelativeEntropy
            (Set.projIcc 0 1 zero_le_one (UCB.empMean (fun s ↦ x s a) (m + 1 + j))) q ≤
              ENNReal.ofReal (f T)} := by
  classical
  set ρ := rewardStackLaw ν π T with hρ
  -- The three almost sure properties of the runs.
  have hR : ∀ᵐ p ∂ρ, ∀ u : Fin T,
      (p.2 u).2 = p.1 (pullCount (p.2 u).1 (Fin.take u u.isLt.le p.2)) (p.2 u).1 :=
    ae_all_iff.2 fun u ↦ ae_reward_eq_stack ν π u
  have hI : ∀ᵐ p ∂ρ, ∀ c, pullCount c (Fin.take k hT p.2) = 1 := by
    have h := hπ.ae_pullCount_take_eq_one ν hT
    rw [← map_snd_rewardStackLaw (ν := ν) (π := π) T] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hM : ∀ᵐ p ∂ρ, ∀ u : Fin T, k ≤ (u : ℕ) → ∀ j,
      boundedKLIndex f (Fin.take u u.isLt.le p.2) j ≤
        boundedKLIndex f (Fin.take u u.isLt.le p.2) (p.2 u).1 := by
    have h := hπ.ae_boundedKLIndex_le_take ν T
    rw [← map_snd_rewardStackLaw (ν := ν) (π := π) T] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  -- The sets of the two sums.
  set S : ℕ → Set ((ℕ → Fin k → ℝ) × History k T) := fun t ↦
    {p | ∃ ht : t ≤ T, boundedKLIndex f (Fin.take t ht p.2) astar ≤ q} with hS
  set E : ℕ → Set ((ℕ → Fin k → ℝ) × History k T) := fun n ↦ {p | Far a q (f T) n p.1} with hE
  have hSm : ∀ t, MeasurableSet (S t) := fun t ↦ by
    by_cases ht : t ≤ T
    · have : S t = (fun p : (ℕ → Fin k → ℝ) × History k T ↦ Fin.take t ht p.2) ⁻¹'
          {g | (boundedKLIndex f g astar : ℝ) ≤ q} := by
        ext p
        simp [hS, ht, Subtype.coe_le_coe]
      rw [this]
      exact (measurableSet_le (measurable_boundedKLIndex f t astar) measurable_const).preimage
        ((History.measurable_take t ht).comp measurable_snd)
    · have : S t = ∅ := by ext p; simp [hS, ht]
      rw [this]
      exact MeasurableSet.empty
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦ (measurableSet_far a q (f T) n).preimage
    measurable_fst
  set one : (ℕ → Fin k → ℝ) × History k T → ℝ≥0∞ := 1 with hone
  -- The bound on one run, almost surely.
  have hrun : ∀ᵐ p ∂ρ, (pullCount a p.2 : ℝ≥0∞) ≤ (1 + m) +
      ∑ t ∈ Ico k T, (S t).indicator one p + ∑ n ∈ Ico (m + 1) (T + 1), (E n).indicator one p := by
    filter_upwards [hR, hI, hM] with p hpR hpI hpM
    have h := pullCount_le_of_run hf hT hpR hpI hpM a astar q m
    have hB : #{u : Fin T | k ≤ (u : ℕ) ∧ boundedKLIndex f (Fin.take u u.isLt.le p.2) astar ≤ q}
        ≤ #{t ∈ Ico k T | p ∈ S t} := by
      refine card_le_card_of_injOn (fun u ↦ (u : ℕ)) (fun u hu ↦ ?_)
        (fun u _ v _ huv ↦ Fin.ext huv)
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq, hS]
      exact ⟨⟨hu.1, u.isLt⟩, u.isLt.le, hu.2⟩
    have hcast : ∀ (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P],
        ((#{t ∈ s | P t} : ℕ) : ℝ≥0∞) = ∑ t ∈ s, if P t then 1 else 0 := fun s P _ ↦ by
      rw [natCast_card_filter]
    have hsumS : ∑ t ∈ Ico k T, (S t).indicator one p =
        ((#{t ∈ Ico k T | p ∈ S t} : ℕ) : ℝ≥0∞) := by
      rw [hcast]
      exact sum_congr rfl fun t _ ↦ by simp [Set.indicator_apply, hone]
    have hsumE : ∑ n ∈ Ico (m + 1) (T + 1), (E n).indicator one p =
        ((#{n ∈ Ico (m + 1) (T + 1) | Far a q (f T) n p.1} : ℕ) : ℝ≥0∞) := by
      rw [hcast]
      exact sum_congr rfl fun n _ ↦ by simp [Set.indicator_apply, hE, hone]
    rw [hsumS, hsumE]
    have h' : pullCount a p.2 ≤ (1 + m) + #{t ∈ Ico k T | p ∈ S t} +
        #{n ∈ Ico (m + 1) (T + 1) | Far a q (f T) n p.1} := by omega
    exact_mod_cast h'
  -- Integrate.
  have hmeasS : ∀ t ∈ Ico k T, AEMeasurable ((S t).indicator one) ρ :=
    fun t _ ↦ (measurable_one.indicator (hSm t)).aemeasurable
  have hmeasE : ∀ n ∈ Ico (m + 1) (T + 1), AEMeasurable ((E n).indicator one) ρ :=
    fun n _ ↦ (measurable_one.indicator (hEm n)).aemeasurable
  have hS_le : ∀ t ∈ Ico k T, ρ (S t) ≤ canonicalLaw ν π t {g | boundedKLIndex f g astar ≤ q} := by
    intro t ht
    have htT : t ≤ T := (mem_Ico.1 ht).2.le
    have : S t = (fun p : (ℕ → Fin k → ℝ) × History k T ↦ Fin.take t htT p.2) ⁻¹'
        {g | boundedKLIndex f g astar ≤ q} := by
      ext p
      simp [hS, htT]
    rw [this, ← map_take_canonicalLaw ν π htT, ← map_snd_rewardStackLaw (ν := ν) (π := π) T,
      Measure.map_map (History.measurable_take t htT) measurable_snd]
    exact Measure.le_map_apply ((History.measurable_take t htT).comp measurable_snd).aemeasurable _
  have hE_le : ∀ n, ρ (E n) ≤ UCB.stackLaw ν {x | Far a q (f T) n x} := by
    intro n
    rw [UCB.stackLaw, ← map_fst_rewardStackLaw (ν := ν) (π := π) T]
    exact Measure.le_map_apply (μ := rewardStackLaw ν π T) measurable_fst.aemeasurable
      {x | Far a q (f T) n x}
  calc ∫⁻ h, (pullCount a h : ℝ≥0∞) ∂canonicalLaw ν π T
      = ∫⁻ p, (pullCount a p.2 : ℝ≥0∞) ∂ρ := by
        have hmeas : Measurable fun h : History k T ↦ (pullCount a h : ℝ≥0∞) :=
          (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp (measurable_pullCount a)
        rw [hρ, ← map_snd_rewardStackLaw (ν := ν) (π := π) T]
        exact lintegral_map hmeas measurable_snd
    _ ≤ ∫⁻ p, (1 + m) + ∑ t ∈ Ico k T, (S t).indicator one p +
          ∑ n ∈ Ico (m + 1) (T + 1), (E n).indicator one p ∂ρ := lintegral_mono_ae hrun
    _ = (1 + m) + ∑ t ∈ Ico k T, ρ (S t) + ∑ n ∈ Ico (m + 1) (T + 1), ρ (E n) := by
        have hgS : AEMeasurable (fun p ↦ ∑ t ∈ Ico k T, (S t).indicator one p) ρ :=
          Finset.aemeasurable_fun_sum _ hmeasS
        have hgE : AEMeasurable (fun p ↦ ∑ n ∈ Ico (m + 1) (T + 1), (E n).indicator one p) ρ :=
          Finset.aemeasurable_fun_sum _ hmeasE
        rw [lintegral_add_right' _ hgE, lintegral_add_left' aemeasurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_finsetSum' _ hmeasS,
          lintegral_finsetSum' _ hmeasE]
        simp only [hone, lintegral_indicator_one (hSm _), lintegral_indicator_one (hEm _)]
    _ ≤ (1 + m) + ∑ t ∈ Ico k T, canonicalLaw ν π t {g | boundedKLIndex f g astar ≤ q} +
          ∑' j : ℕ, UCB.stackLaw ν {x | Far a q (f T) (m + 1 + j) x} := by
        gcongr with t ht
        · exact hS_le t ht
        · rw [sum_Ico_eq_sum_range]
          exact (sum_le_sum fun j _ ↦ hE_le (m + 1 + j)).trans (sum_le_tsum _)
    _ = _ := by rfl

end Cslib.MachineLearning.KLUCB
